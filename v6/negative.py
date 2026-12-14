"""Run a positive control and reject a deliberately weakened cover in a temp directory.
Called after the clean build with the compiled project on LEAN_PATH.
"""
from pathlib import Path
import subprocess
import tempfile

def test():
    src=Path(__file__).resolve().parent/"formal/endpoint/K00.lean"
    code="\n".join(src.read_text().splitlines()[:9])+"\nend C94.Temporal.Speed\n"
    assert 'theorem h0 ' in code
    with tempfile.TemporaryDirectory() as t:
        p=Path(t)/'Control.lean'
        for invalid in (False,True):
            data=code.replace("⟨1569206000001000000,[]⟩","⟨0,[]⟩") if invalid else code
            assert (data!=code)==invalid
            p.write_text(data)
            r=subprocess.run(["lean","-DautoImplicit=false",p.name],cwd=t,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            print('invalid' if invalid else 'original','exit code',r.returncode,flush=True)
            if invalid:
                print(r.stdout)
                if r.returncode!=1 or "is false" not in r.stdout or "chart.all (low r0 b0)" not in r.stdout or "error:" not in r.stdout or r.stdout.count("error:")!=1:
                    raise RuntimeError("Unexpected rejection status")
            elif r.returncode!=0:
                raise RuntimeError(r.stdout)
    print("PASS. Row 0 accepted with the original cover and rejected when its whole-bin density is zero.")
if __name__=="__main__":test()
