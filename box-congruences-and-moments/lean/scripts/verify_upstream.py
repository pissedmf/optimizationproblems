"""Check the adapted statement in the offline build.

To compare the full import list as well, pass the unmodified upstream
lean/OAI/NumberTheory/Vojta/Statements.lean as the sole argument.
"""
from hashlib import sha256
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
FILE = ROOT / "BoxMoments" / "Vojta" / "Upstream.lean"
REV = "d8a83e95f2784780115951f4e26343f0de305676"
FILE_HASH = "3ceeb58dc38e6800f5b726fb16a971051d50b0b2b64a5f67a2b867fb32e1004b"
BODY_HASH = "b09a4980ac32229b7f14dcc66bf7fe6c5dcae5df4f79777b9ef0cedfa62a4f19"
START = "@[expose] public section"
END = "end Arithmetic"


def body(s):
    return s[s.index(START):s.index(END)+len(END)]


def digest(s):
    return sha256(s.encode("utf-8")).hexdigest()


def verify(source=None):
    local = FILE.read_text(encoding="utf-8")
    if REV not in local or digest(body(local)) != BODY_HASH:
        raise SystemExit("Upstream declaration block differs from the recorded revision.")
    if local.split(END, 1)[1].strip() != "end OAI.NumberTheory.Vojta":
        raise SystemExit("Unexpected declarations after the upstream block.")
    if source:
        orig = Path(source).read_text(encoding="utf-8").rstrip() + "\n"
        if digest(orig) != FILE_HASH or body(orig) != body(local):
            raise SystemExit("Supply the matching Statements.lean at revision " + REV)
        module = "Mathlib.RingTheory.DedekindDomain.AdicValuation"
        imports = orig.split("/-!", 1)[0].replace(
            module + "\n", module + ".Completion\npublic import " + module + ".Valuation\n")
        if imports != local.split("/-!", 1)[0]:
            raise SystemExit("Unexpected change to the upstream imports.")
    print("OpenAI statement source matches the recorded declaration block at " + REV)
    print("This checks source identity. The theorem itself is an explicit premise.")


if __name__ == "__main__":
    verify(sys.argv[1] if len(sys.argv) == 2 else None)
