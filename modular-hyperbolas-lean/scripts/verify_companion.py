"""Build both libraries, check the bridge statements and replay the bridge."""
from pathlib import Path
import json
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OTHER = ROOT.parent / "box-congruences-and-moments" / "lean"
BUILD = ROOT / ".lake" / "companion"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(cwd, *args, env):
    print("+", cwd.name, " ".join(args), flush=True)
    p = subprocess.run(args, cwd=cwd, env=env, encoding="utf-8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode or re.search(r"(?mi)^.*(?:warning|error)(?:\([^)]*\))?:", p.stdout):
        raise SystemExit(p.stdout or f"{args} exited {p.returncode}")
    return p.stdout


def toolchain(project):
    return (project / "lean-toolchain").read_text(encoding="utf-8").strip()


def packages(project):
    manifest = (project / "lake-manifest.json").read_text(encoding="utf-8")
    return json.loads(manifest)["packages"]


def main():
    if not (OTHER / "BoxMoments.lean").is_file():
        raise SystemExit("Keep both project folders next to each other for this optional check.")
    if toolchain(ROOT) != toolchain(OTHER) or packages(ROOT) != packages(OTHER):
        raise SystemExit("The toolchains or package pins do not match.")

    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "2")
    for directory in (ROOT, OTHER):
        run(directory, "lake", "build", env=env)

    BUILD.mkdir(parents=True, exist_ok=True)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [BUILD, OTHER / ".lake" / "build" / "lib" / "lean"]))
    audit = run(ROOT, "lake", "env", "lean", "-o", str(BUILD / "Companion.olean"),
                "Companion.lean", env=env)
    source = (ROOT / "Companion.lean").read_text(encoding="utf-8")
    names = set(re.findall(r"(?m)^(?:theorem|lemma) (\w+)", source)) | {"threefold"}
    required = {"offsets_of_bounded_degree", "local_polynomials_of_bounded_degree",
                "strict", "weighted", "products", "offsets", "local_polynomials", "gap"}
    reports = re.findall(
        r"(?m)^'ModularHyperbolas\.Companion\.(\w+)' "
        r"(?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", audit)
    if not required <= names or {n for n, _ in reports} != names or len(names) != len(reports):
        raise SystemExit(f"Unexpected independent checks\n{audit}")
    for name, axioms in reports:
        deps = {a.strip() for a in axioms.split(",") if a.strip()}
        if not deps <= ALLOWED:
            raise SystemExit(f"{name} has unexpected axiom dependencies {deps - ALLOWED}")
    print(f"Checked {len(names)} companion declarations.")
    log = run(ROOT, "lake", "env", "leanchecker", "-v", "Companion", env=env)
    if re.findall(r"(?m)^replaying (\S+)", log) != ["Companion"]:
        raise SystemExit(f"Unexpected replay result\n{log}")
    print("Companion kernel replay passed.")


if __name__ == "__main__":
    main()
