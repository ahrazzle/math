"""Bundle the local theorem modules as one Mathlib-dependent Lean file."""
import argparse
from pathlib import Path
import re

BASE = Path(__file__).resolve().parent
OUT = BASE/"Extras"/"GroemerDisksStandalone.lean"


def build():
    seen = set()
    headers = []
    bodies = []

    def visit(module):
        if module in seen:
            return
        seen.add(module)
        if module.startswith("Mathlib."):
            headers.append("public import "+module)
            return
        if module.split(".")[0]!="GroemerDisks":
            raise ValueError("unexpected dependency "+module)
        p = BASE.joinpath(*module.split(".")).with_suffix(".lean")
        source = p.read_text()
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b",source):
            raise ValueError("review proof source "+str(p))
        pieces = []
        for s in source.splitlines():
            if s in ("module","@[expose] public section"):
                continue
            if s.startswith("public import "):
                visit(s.split()[-1])
            else:
                pieces.append(s)
        bodies.append("-- "+module+"\n"+"\n".join(pieces).strip())

    visit("GroemerDisks")
    expected = {p.stem for p in (BASE/"GroemerDisks").glob("*.lean")}
    if expected!={m.split(".")[-1] for m in seen if m.startswith("GroemerDisks.")}:
        raise ValueError("module coverage differs")
    return ("module\n"+"\n".join(headers)+"\n\n@[expose] public section\n\n"+
            "\n\n".join(bodies)+"\n\n#print axioms GroemerDisks.Face.triangle_lemma\n"+
            "#print axioms GroemerDisks.mesh_bound\n#print axioms GroemerDisks.last_step\n"+
            "#print axioms GroemerDisks.certificate_theorem\n#print axioms GroemerDisks.exceptional_121\n"+
            "#print axioms GroemerDisks.Mesh.distance_stability\n"+
            "#print axioms GroemerDisks.Mesh.closed_alternatives\n"+
            "#print axioms GroemerDisks.Plane.coordinates\n#print axioms GroemerDisks.Plane.first_optimum\n"+
            "#print axioms GroemerDisks.Plane.of_rep\n#print axioms GroemerDisks.Mesh.second_window\n"+
            "#print axioms GroemerDisks.Face.twice_price\n#print axioms GroemerDisks.Mesh.weighted\n"+
            "#print axioms GroemerDisks.Notch.unit_budget\n#print axioms GroemerDisks.Notch.Fan.rigid\n"+
            "#print axioms GroemerDisks.Mesh.missing_step\n#print axioms GroemerDisks.Mesh.interval\n#print axioms GroemerDisks.Plane.Corner.transition\n"+
            "#print axioms GroemerDisks.Plane.Small.classify\n#print axioms GroemerDisks.Plane.Small.realize\n"+
            "#print axioms GroemerDisks.Plane.Small.shared\n"+
            "#print axioms GroemerDisks.Plane.Net.boundary_bound\n"+
            "#print axioms GroemerDisks.Plane.Net.through_ten\n"+
            "#print axioms GroemerDisks.Plane.Net.reduce_all\n"+
            "#print axioms GroemerDisks.Plane.Net.first_short\n"+
            "#print axioms GroemerDisks.Plane.Net.all_sites\n"+
            "#print axioms GroemerDisks.Plane.Net.disk_inequality\n"+
            "#print axioms GroemerDisks.Plane.Net.all_121\n"+
            "#print axioms GroemerDisks.Plane.Net.minimum_121\n"+
            "#print axioms GroemerDisks.Plane.Net.Cell.intersection\n"+
            "#print axioms GroemerDisks.Plane.Net.cell_cover\n"+
            "#print axioms GroemerDisks.Plane.Net.UnitMesh.tiles\n"+
            "#print axioms GroemerDisks.Plane.Net.geometric_rigidity\n"+
            "#print axioms GroemerDisks.Plane.Net.Arithmetic.million_frames\n"+
            "#print axioms GroemerDisks.Plane.Net.sharp_of_upper\n"+
            "#print axioms GroemerDisks.Plane.Net.sharp_of_dickson\n"+
            "#print axioms GroemerDisks.Plane.Net.through_million\n"+
            "#print axioms GroemerDisks.Plane.Net.tiled_121\n")


if __name__=="__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--check",action="store_true")
    if cli.parse_args().check:
        if build()!=OUT.read_text():
            raise SystemExit("Standalone source differs")
        print("Standalone source matches all local modules")
    else:
        OUT.parent.mkdir(exist_ok=True)
        OUT.write_text(build())
