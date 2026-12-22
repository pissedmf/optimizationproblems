"""Rebuild the library, check the restated target, audit axioms and replay modules."""
from pathlib import Path
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*args):
    print("+", " ".join(args), flush=True)
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "2")
    proc = subprocess.run(args, cwd=ROOT, env=env, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode or re.search(r"(?mi)^.*(?:warning|error)(?:\([^)]*\))?:", proc.stdout):
        raise SystemExit(proc.stdout or f"{args} exited {proc.returncode}")
    return proc.stdout


def public_names():
    # The modules here use named namespace blocks and direct theorem declarations.
    for path in sorted((ROOT / "ModularHyperbolas").glob("*.lean")):
        stack = []
        for line in path.read_text(encoding="utf-8").splitlines():
            start = re.match(r"^namespace (\S+)", line)
            end = re.match(r"^end (\S+)", line)
            decl = re.match(r"^(?:@\[.*?\] )?(?:theorem|lemma) ([^\s(:]+)", line)
            if start:
                stack.append(start[1])
            elif end and stack and end[1] == stack[-1]:
                stack.pop()
            elif decl:
                yield ".".join(stack + [decl[1]])


def main():
    print(run("lake", "env", "lean", "--version").strip())
    print(run("lake", "build").strip())
    expected = set(public_names()) | {"offset_form"}
    audit = run("lake", "env", "lean", "Audit.lean")
    reports = re.findall(
        r"(?m)^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
        audit)
    checked = set()
    used = set()
    for name, axioms in reports:
        checked.add(name)
        deps = {a.strip() for a in axioms.split(",") if a.strip()}
        if deps - ALLOWED:
            raise SystemExit(f"{name} uses unexpected axioms {sorted(deps - ALLOWED)}")
        used.update(deps)
    if expected != checked or len(reports) != len(checked):
        raise SystemExit(f"Check Audit.lean for duplicates or differences {sorted(expected ^ checked)}")
    print(f"Checked {len(checked)} declarations. Axioms used: {', '.join(sorted(used))}.")
    log = run("lake", "env", "leanchecker", "-v", "ModularHyperbolas")
    targets = {f"ModularHyperbolas.{p.stem}" for p in (ROOT / "ModularHyperbolas").glob("*.lean")}
    targets.add("ModularHyperbolas")
    replayed = set(re.findall(r"(?m)^replaying (\S+)", log))
    if targets != replayed:
        raise SystemExit(f"Unexpected replay set {sorted(targets ^ replayed)}")
    print(f"Kernel replay passed for all {len(targets)} library modules.")


if __name__ == "__main__":
    main()
