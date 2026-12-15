"""Append the post-transition section to the four-supplement disk bundle."""

from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
prior = (here.parent / "critical/lean/Extras/EndpointStandalone.lean").read_text()
branch = (here / "lean/Branch.lean").read_text()
if re.findall(r"^(?:public )?import .+$", branch, re.M) != ["public import Endpoint"]:
    raise ValueError("inspect changed imports")
src = (
    prior
    + "\n-- branch/lean/Branch.lean\n"
    + branch.split("@[expose] public section", 1)[1].strip()
    + "\n"
)
if re.search(r"\b(sorry|admit|axiom|native_decide)\b", src):
    raise ValueError("review sources")
out = here / "lean/Extras/BranchStandalone.lean"
if "--check" in sys.argv:
    if out.read_text() != src:
        raise SystemExit("standalone file changed")
    print("BranchStandalone.lean matches the parent and supplements")
else:
    out.parent.mkdir(exist_ok=True)
    out.write_text(src)
