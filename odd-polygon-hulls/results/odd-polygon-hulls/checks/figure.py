"""Reproduce the README diagram using the same geometry as the examples."""
from pathlib import Path
from zigzag import build

def draw(k, x):
    n = 3*k+2
    _, centers, cells, mids = build(k, n)
    vertices = sum(cells, [])
    left = min(p.imag for p in vertices)
    right = max(p.imag for p in vertices)
    top = max(p.real for p in vertices)
    scale = 365/(right-left)
    def xy(z):
        return x+scale*(z.imag-(left+right)/2), 22+scale*(top-z.real)
    def path(points):
        return " ".join("%.2f,%.2f" % xy(p) for p in points)
    yield f'<polygon points="{path(mids)}" fill="#d9f1ea"/>'
    for i, poly in enumerate(cells):
        color = "#fff" if i % 2 else "#e3ebf3"
        yield f'<polygon points="{path(poly)}" fill="{color}" stroke="#658095"/>'
    yield f'<polyline points="{path(centers)}" fill="none" stroke="#65778c" stroke-dasharray="3 3"/>'
    yield f'<path d="M{path([mids[0], mids[-1]])}" stroke="#118873" stroke-dasharray="2 3"/>'
    yield f'<polyline points="{path(mids)}" stroke="#00796d" stroke-width="3" fill="none"/>'
    for j, p in enumerate(mids):
        color, r = ("#c74d20",4.5) if j%3 == 0 else ("#00796d",2.6)
        a,b = xy(p)
        yield f'<circle cx="{a:.2f}" cy="{b:.2f}" r="{r}" fill="{color}" stroke="white"/>'
    label = "pentagons" if k == 5 else "heptagons"
    yield f'<text x="{x}" y="157" font-size="18" font-weight="bold">{n} {label}</text>'
    yield f'<text x="{x}" y="179" font-size="14">{k} straight runs</text>'

if __name__ == "__main__":
    pieces = ['<svg xmlns="http://www.w3.org/2000/svg" width="900" height="270" viewBox="0 0 900 270">',
              '<title>Two zigzags and their side midpoints</title>',
              '<rect width="900" height="270" rx="12" fill="#f7f9fb"/>',
              '<g font-family="DejaVu Sans, sans-serif" text-anchor="middle" fill="#172f46" stroke-linejoin="round">',
              *draw(5,225),*draw(7,675),'</g></svg>']
    Path(__file__).resolve().parents[1].joinpath("paper","zigzags.svg").write_text("\n".join(pieces)+"\n")
