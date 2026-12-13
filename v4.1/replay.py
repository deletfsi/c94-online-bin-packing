"""Integer cross-check of the 6,000 compressed knapsacks. Lean reads no output from this script."""
from ast import literal_eval
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path
import subprocess
import sys

V4 = Path(__file__).resolve().parents[1] / "v4"
SCALE = 10**18
TARGET = 1569455043497823049
OLD = 1569455043498000000


def parcels():
    for part in range(78):
        path = V4 / "formal" / "C94" / f"Part{part:02d}.lean"
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.lstrip().startswith("⟨"):
                text = line.strip().rstrip(",").rstrip("]").replace("⟨", "(").replace("⟩", ")")
                yield literal_eval(text)


def fits(entries, index, num, den, available):
    """Bound integer profit. Strict capacity excludes an exact equality."""
    while index < len(entries):
        u, v, profit = entries[index]
        x, y = num*v, den*u
        if x*profit <= available*y:
            return True
        index += 1
        for count in range((x-1)//y, 0, -1):
            remain = available - count*profit
            if remain < 0 or not fits(entries, index, x-count*y, den*v, remain):
                return False
    return True


def check_row(bound, n, d, offset, target):
    density, entries = bound
    budget = (target*d - density*n - offset*SCALE*d)//d
    if budget < 0:
        return False
    if any(min(a, b) < 1 or c < 0 for a, b, c in entries):
        raise ValueError("Malformed option")
    for (a, b, c), (u, v, w) in zip(entries, entries[1:]):
        if b*c*u < v*w*a:
            raise ValueError("Rates out of order")
    return fits(entries, 0, n, d, budget)


def violations(rows, target):
    for index, ((n, d0), full, residual) in enumerate(rows):
        if not check_row(full, 1, 1, 0, target):
            yield index, "whole"
        if not check_row(residual, n, d0+1, 1, target):
            yield index, "gap"


def main():
    rows = list(parcels())
    if len(rows) != 3000:
        raise ValueError("Wrong row count")
    bad = list(violations(rows, TARGET))
    if bad:
        raise ValueError(bad[:5])
    print("PASS 3000 whole-bin and 3000 residual inequalities at", TARGET)
    bad = list(violations(rows, TARGET-1))
    if bad != [(2706, "gap")]:
        raise ValueError(f"Unexpected negative control: {bad[:5]}")
    print("PASS at one less numerator the residual test fails at zero-based row 2706")
    peak = Fraction(subprocess.check_output(
        [sys.executable, "-B", str(V4 / "verify/peak.py"), "--coefficient"], text=True).strip())
    if not 0 < Fraction(TARGET, SCALE) - peak < Fraction(3, SCALE):
        raise ValueError("Unexpected distance to the v4 proxy witness")
    eps = Fraction(1, 4240000)
    items = [Fraction(1, 2), Fraction(1, 3), Fraction(101, 1000),
             Fraction(19, 320), Fraction(1, 159)]
    if sum(x + eps for x in items) != Fraction(847999, 848000):
        raise ValueError("Incorrect five-item witness")
    surcharge = 3572 * (Fraction(7686, 50000) + Fraction(11, 20)) - 656*Fraction(11, 20)
    saving = 2*341 + Fraction(53, 100)*(3422-641)
    if not surcharge <= saving:
        raise ValueError("Pool estimate failed")
    with localcontext() as ctx:
        ctx.prec = 32
        print("v4 proxy witness", Decimal(peak.numerator)/Decimal(peak.denominator))
        print("v4.1 upper bound", Decimal(TARGET)/SCALE)
        print("Coefficient decrease relative to published v4", Decimal(OLD-TARGET)/SCALE)
        print("Surcharge", float(surcharge), "saving", float(saving))
    print("Five-item load", sum(x + eps for x in items))
    print("PASS arithmetic cross-check. Run check_lean.sh for the full online theorem.")


if __name__ == "__main__":
    main()
