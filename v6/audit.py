from pathlib import Path
import re,sys
if not __debug__: raise RuntimeError("assertions required")
for name,log in zip(sys.argv[1::2],sys.argv[2::2]):
    ns=[ln.split()[-1] for ln in Path(name).read_text().splitlines() if ln.startswith("#print axioms ")]
    s=Path(log).read_text()
    assert ns and 'error:' not in s and 'declaration uses' not in s
    for key in ns:
        line=re.findall(r"'"+re.escape(key)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",s)
        if len(line)!=1: raise RuntimeError(key)
        extra=set(x.strip() for x in line[0].split(',')) - {'','Classical.choice','Quot.sound','propext'}
        if extra: raise RuntimeError((key,extra))
    print(f'{len(ns)} accepted reports for {name}')
