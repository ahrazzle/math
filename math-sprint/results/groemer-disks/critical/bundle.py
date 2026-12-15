"""Join the disk project's Lean sources and four supplements. No network required."""

from pathlib import Path
import re
import sys

base = Path(__file__).resolve().parent
root = base.parent
out = base / "lean" / "Extras" / "EndpointStandalone.lean"
src = (root / "lean" / "Extras" / "GroemerDisksStandalone.lean").read_text()
for name in (
    "lean/Extras/Radial.lean",
    "outer/lean/Outer.lean",
    "defects/lean/Defects.lean",
    "critical/lean/Endpoint.lean",
):
    text = (root / name).read_text()
    if re.findall(r"^(?:public )?import .+$", text, re.M) != [
        "public import GroemerDisks"
    ]:
        raise ValueError(name)
    src += (
        "\n-- "
        + name
        + "\n"
        + text.split("@[expose] public section", 1)[1].strip()
        + "\n"
    )
if re.search(r"\b(sorry|admit|axiom|native_decide)\b", src):
    raise ValueError("review sources")
if "--check" in sys.argv:
    if src != out.read_text():
        raise SystemExit("EndpointStandalone.lean differs")
    print("Endpoint bundle agrees with parent standalone and four supplements")
else:
    out.parent.mkdir(exist_ok=True)
    out.write_text(src)
