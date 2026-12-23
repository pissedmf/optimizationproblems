"""Run the build, check independent target statements and replay all modules."""
from pathlib import Path
import os
import re
import subprocess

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


def main():
    print(run("lake", "env", "lean", "--version").strip())
    print(run("lake", "build").strip())
    sources = sorted((ROOT / "BoxMoments").rglob("*.lean"))
    expected = {".".join(p.relative_to(ROOT).with_suffix("").parts) for p in sources}
    expected.add("BoxMoments")
    audit = run("lake", "env", "lean", "Audit.lean")
    counts = re.findall(r"(?m)^AUDIT (\S+) (\d+)$", audit)
    observed = {name for name, _ in counts}
    if observed != expected or len(counts) != len(expected):
        raise SystemExit(f"Unexpected module audit {sorted(observed ^ expected)}\n{audit}")
    total = sum(int(n) for _, n in counts)
    if f"TOTAL {total}" not in audit or total == 0:
        raise SystemExit("Missing audit summary")
    reports = re.findall(r"(?m)^'Audit\.([\w]+)' depends on axioms: \[([^\]]*)\]", audit)
    if {name for name, _ in reports} != {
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
    log = run("lake", "env", "leanchecker", "-v", "BoxMoments")
    replayed = set(re.findall(r"(?m)^replaying (\S+)", log))
    if replayed != expected:
        raise SystemExit(f"Unexpected replay set {sorted(replayed ^ expected)}\n{log}")
    print(f"Kernel replay passed for all {len(expected)} library modules, including the root.")


if __name__ == "__main__":
    main()
