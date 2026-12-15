"""Optional independent cross-check of the output of generate()."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run

here = Path(__file__).resolve().parent
gale = (here/"gale.cpp").read_text().split("int main(){")[0]
tests = (here/"stress4.inc").read_text()
with TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/"test")
    src = Path(tmp)/"test.cpp"
    src.write_text(gale + "\n" + tests)
    run(["g++","-O3","-D_GLIBCXX_ASSERTIONS","-std=c++17","-I",str(here),str(src),"-o",exe],check=True)
    run([exe],check=True)
