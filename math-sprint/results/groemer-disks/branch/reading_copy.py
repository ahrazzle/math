"""Optional bookmarked PDF of the six papers. Requires PyMuPDF."""

from pathlib import Path
import sys
import fitz

root = Path(__file__).resolve().parents[1]
doc = fitz.open()
bookmarks = []
texts = []
for name, title, titles in [
    (
        "branch/paper/paper.pdf",
        "V  After the first transition",
        [],
    ),
    ("critical/paper/paper.pdf", "IV  The sharp universal radius", []),
    ("paper/paper.pdf", "Minimum hulls of equal disks via angular defect", []),
    ("paper/radial.pdf", "I  Radial estimates", []),
    ("outer/paper/paper.pdf", "II  A necessary boundary structure", []),
    ("defects/paper/paper.pdf", "III  The first irregular layer", []),
]:
    with fitz.open(root / name) as part:
        first = len(doc) + 1
        bookmarks.append([1, title, first])
        bookmarks.extend([2, label, first + page - 1] for page, label in titles)
        for level, label, page in part.get_toc():
            if 1 <= page <= len(part):
                bookmarks.append([1 + level, label, first + page - 1])
        texts.extend(p.get_text() for p in part)
        doc.insert_pdf(part)
doc.set_toc(bookmarks)
doc.set_metadata(
    {
        "title": "After the first transition in finite disk packings and supporting drafts"
    }
)
doc.save(sys.argv[1], garbage=3, deflate=True)
with fitz.open(sys.argv[1]) as result:
    if [p.get_text() for p in result] != texts or len(result) != len(texts):
        raise ValueError("text comparison failed")
    print(len(result), "pages matched the individual manuscripts")

