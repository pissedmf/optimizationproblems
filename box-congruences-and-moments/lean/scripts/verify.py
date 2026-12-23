"""Run the build, check independent target statements and replay all modules."""
from pathlib import Path
import os
import sys
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*args):
    print("+", " ".join(args), flush=True)
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "3")
    if "leanchecker" in args:
        env["LEAN_NUM_THREADS"] = os.environ.get("BOX_REPLAY_THREADS", "1")
    result = subprocess.run(args, cwd=ROOT, env=env, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    issues = re.search(r"(?mi)^.*(?:warning|error)(?:\([^)]*\))?:", result.stdout)
    if result.returncode or issues:
        raise SystemExit(result.stdout or f"{args} exited {result.returncode}")
    return result.stdout


def check_declarations(expected):
    # In Lean's module system, a public interface may present a theorem as
    # an opaque placeholder. Import the complete bodies of every source
    # file, including private declarations, before inspecting constants.
    imports = "\n".join(f"import all {m}" for m in sorted(expected))
    source = """module

import Lean.Util.CollectAxioms
""" + imports + """

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let header := (← getEnv).header
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  for i in [:header.moduleNames.size] do
    let mod := header.moduleNames[i]!
    if (`BoxMoments).isPrefixOf mod then
      let mut count : Nat := 0
      for ci in header.moduleData[i]!.constants do
        if let .axiomInfo _ := ci then
          throwError "Unexpected axiom {ci.name} in {mod}"
        let deps ← collectAxioms ci.name
        for dep in deps do
          unless allowed.contains dep do
            throwError "Unexpected dependency {dep} in {ci.name}"
        if ci.isTheorem && !ci.name.isInternal && !isPrivateName ci.name then
          count := count + 1
      total := total + count
      logInfo m!"AUDIT {mod} {count}"
  logInfo m!"TOTAL {total}"
"""
    with TemporaryDirectory(dir=ROOT / ".lake", prefix="audit-") as tmp:
        target = Path(tmp) / "ProofAudit.lean"
        target.write_text(source, encoding="utf-8")
        return run("lake", "env", "lean", str(target))


def main():
    print(run(sys.executable, "scripts/verify_upstream.py").strip())
    print(run("lake", "env", "lean", "--version").strip())
    print(run("lake", "build").strip())
    print(run("lake", "build", "Solution").strip())
    sources = sorted((ROOT / "BoxMoments").rglob("*.lean"))
    expected = {".".join(p.relative_to(ROOT).with_suffix("").parts) for p in sources}
    expected.add("BoxMoments")
    audit = run("lake", "env", "lean", "Audit.lean")
    full = check_declarations(expected)
    counts = re.findall(r"(?m)^AUDIT (\S+) (\d+)$", full)
    observed = {name for name, _ in counts}
    if observed != expected or len(counts) != len(expected):
        raise SystemExit(f"Unexpected module audit {sorted(observed ^ expected)}\n{full}")
    total = sum(int(n) for _, n in counts)
    if f"TOTAL {total}" not in full or total == 0:
        raise SystemExit("Missing audit summary")
    reports = re.findall(r"(?m)^'Audit\.([\w]+)' depends on axioms: \[([^\]]*)\]", audit)
    if {name for name, _ in reports} != {
        "moving_example_check", "volume_check", "four_inputs_check",
        "averages_check",
        "canonical_count_check", "canonical_pair_check",
        "specialization_check", "product_specialization_check", "necessity_check",
        "power_check", "hyperbola_check", "repeated_check", "adelic_check", "bilinear_check",
        "field_check", "values_check",
        "pair_check",
        "triple_check",
        "widths_check",
        "ratio_check",
        "parameters_check",
        "geometry_check", "modulus_check",
        "paths_check", "witness_check",
        "incidence_check", "local_patch_check",
        "identity_check", "curve_check", "surface_check",
        "separate_check",
        "sixth_check", "small_check",
        "wide_check",
        "reduced_check",
        "classes_check",
        "triangle_check", "fifth_check",
        "obstruction_check",
        "projection_check", "fourth_check",
        "ray_check", "cubes_check",
        "section_check", "discrepancy_check",
        "successive_check",
        "partial_comparison_check",
        "monic_contact_check", "monic_exact_check",
        "jet_check", "exact_comparison_check",
        "cluster_check", "clustered_comparison_check",
        "incidence_model_check",
        "affine_family_check", "rational_lift_check", "rigidity_check",
        "partial_models_check", "path_models_check", "witness_product_check",
        "partial_maps_check", "cluster_maps_check", "exact_maps_check",
        "residual_check", "path_list_check",
        "surface_divisors_check", "surface_numerical_check", "surface_global_check",
        "diagonal_center_check", "affine_ideals_check", "generator_check"
    }:
        raise SystemExit(f"Missing independent checks\n{audit}")
    for name, axioms in reports:
        deps = {a.strip() for a in axioms.split(",") if a.strip()}
        if deps - ALLOWED:
            raise SystemExit(f"Unexpected dependencies in {name} {sorted(deps - ALLOWED)}")
        print(f"{name} uses {', '.join(sorted(deps))}")
    print(f"Dependency audit passed. Found {total} public theorem declarations including generated lemmas.")
    text = "\n".join(p.read_text(encoding="utf-8") for p in sources)
    written = len(re.findall(r"(?m)^(?:@\[.*?\] )?(?:theorem|lemma) ", text))
    print(f"Source files contain {written} explicit theorem or lemma statements.")
    # Comparator checks Solution against the independent Challenge targets.
    log = run("lake", "env", "leanchecker", "-v", "BoxMoments", "Solution")
    expected.add("Solution")
    replayed = set(re.findall(r"(?m)^replaying (\S+)", log))
    if replayed != expected:
        raise SystemExit(f"Unexpected replay set {sorted(replayed ^ expected)}\n{log}")
    print(f"Kernel replay passed for all {len(expected)} proof modules, including the root and Solution.")


if __name__ == "__main__":
    main()
