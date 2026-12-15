"""Regenerate the 121-disk construction in SVG with no third-party dependencies."""
from pathlib import Path
import sys
from math import sqrt
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from minimum import witness,centers,bound

def draw():
    n=121
    info = bound(n)
    cuts = witness(n,info['steps'])
    cells = list(centers(cuts))
    assert len(set(cells))==n
    s,x,y,z = cuts
    hull = [(x,0),(s-y,0),(s-y,y),(z,s-z),(0,s-z),(0,x)]
    def step(p,q):
        a,b = (u-v for u,v in zip(p,q))
        return max(abs(a),abs(b),abs(a+b))
    pairs = list(zip(hull,hull[1:]+hull[:1]))
    assert all(u in cells for u in hull) and sum(step(u,v) for u,v in pairs)==info['steps']
    radius = 21
    X = [2*i+j for i,j in cells]
    center = (max(X)+min(X))/2
    def xy(p):
        i,j = p
        return 350+radius*(2*i+j-center), 403-radius*sqrt(3)*(j-(s-z)/2)
    def coords(seq):
        return " ".join(f'{a:.4f},{b:.4f}' for a,b in map(xy,seq))
    navy,jade,light,clay='#173955','#00796d','#dbf3ee','#ae4927'
    lines = [f'''<svg xmlns="http://www.w3.org/2000/svg" width="700" height="744" viewBox="0 0 700 744">
<title>A Groemer packing of 121 disks</title>
<desc>Start with a lattice triangle of side 22. Cut the corners at depths 10, 10 and 9. The orange polygon joins boundary centers.</desc>
<rect width="700" height="744" fill="#fff"/>
<g font-family="DejaVu Sans,sans-serif" fill="{navy}">
<text x="350" y="40" text-anchor="middle" font-weight="bold" font-size="25">121 unit disks</text>
<text x="350" y="69" text-anchor="middle" font-size="16">37 center-to-center steps around the boundary</text>
<polygon points="{coords(hull)}" stroke="#f5d7ba" stroke-width="{2*radius}" fill="#f5d7ba" stroke-linejoin="round"/>''']
    count=0
    for i,j in sorted(cells):
        u,v=xy((i,j))
        bd = i+j in (s,x) or i in (0,s-y) or j in (0,s-z)
        count += int(bd)
        lines.append(f'<circle cx="{u:.4f}" cy="{v:.4f}" r="{radius}" fill="{light if bd else "#f6fafb"}" stroke="{jade if bd else navy}" stroke-width="1.1"/>')
    assert count==37
    lines.append(f'<polygon points="{coords(hull)}" stroke="{clay}" fill="none" stroke-width="2.3"/>')
    for p in cells:
        u,v=xy(p)
        lines.append(f'<circle cx="{u:.4f}" cy="{v:.4f}" r="2.1" fill="{navy}"/>')
    for p,q in pairs:
        a,b=xy(p)
        c,d=xy(q)
        u,v=(a+c)/2,(b+d)/2
        length = ((a-c)**2+(b-d)**2)**.5
        u,v=u+40*(b-d)/length,v+40*(c-a)/length
        lines.append(f'<text x="{u:.2f}" y="{v+6:.2f}" text-anchor="middle" font-size="18" font-weight="bold" fill="{clay}">{step(p,q)}</text>')
    lines.append(f'''<text x="350" y="712" text-anchor="middle" font-size="18">Disk hull area = 74 + 203√3 + π</text>
</g></svg>''')
    return "\n".join(lines)+"\n"

if __name__=="__main__":
    out = Path(__file__).resolve().parents[1]/"packing121.svg"
    if "--check" in sys.argv:
        assert out.read_text()==draw()
        print("matched 121 disks and 37 boundary steps")
    else:
        out.write_text(draw())
