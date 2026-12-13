"""Modified for v3 from Will Kirschenman under the MIT license.
Reduced to core pricing routines for the temporal certificate, 2026-12-13.
Verify AH scenario weights and strict-capacity multisets with rational arithmetic."""

from fractions import Fraction as F
from functools import lru_cache
from math import gcd, lcm
from pathlib import Path
from collections import defaultdict
from bisect import bisect_left
import argparse
import os

if not __debug__:
    raise RuntimeError("exact checks require Python assertions")

ONE, HALF, THIRD = F(1), F(1, 2), F(1, 3)
LEGACY_RESERVES = {1: F(17, 60), 2: ONE}


def read(path):
    return [line.split() for line in Path(path).read_text().splitlines()]


def hybrid(bands):
    if not bands:
        return False
    mode = Path(bands).with_name("closure")
    if not mode.exists():
        return False
    assert mode.read_text() == "hybrid-uniform\n", "tiny closure mode"
    return True


class Model(tuple):
    def anchor(self, x, y):
        if not self.global_anchors or y > THIRD:
            return None
        b=self[0]
        j=bisect_left(self.neg_boundaries, -(1-y)/2)
        if j < 2 or j > self.last_large:
            return None
        split=1-y-b[j-1]
        if 1-2*b[j-1] <= x and b[j]<split<b[j-1]:
            assert self.anchor_scale*(split-b[j])<=1, "global anchor discount"
            return j,split
        return None

    def factor(self, x, y):
        return self.tiny_factors.get((x, y), ONE)


def model(bounds, shares, bands):
    b = [F(value) for j, value in read(bounds)]
    assert all(int(j) == i for i, (j, _) in enumerate(read(bounds)))
    assert b[:2] == [ONE, HALF] and THIRD in b and b[-1] > 0
    assert all(h > l for h, l in zip(b, b[1:]))
    spec = Path(bounds).with_name("reserves")
    reserves = dict(LEGACY_RESERVES)
    if spec.is_file():
        data = read(spec)
        reserves = {int(i): F(q) for i, q in data}
        assert list(reserves) == list(range(1, len(data) + 1))
        assert all(0 < q <= ONE for q in reserves.values())
    p = defaultdict(dict)
    for j, i, alpha in read(shares):
        j, i = int(j), int(i)
        assert i not in p[j]
        p[j][i] = F(alpha)
    end = len(b)
    assert set(p) == set(range(2, end + 1))
    cuts = {F(0), *b[1:]}
    for j, row in p.items():
        assert (
            all(i > 0 and q > 0 for i, q in row.items()) and sum(row.values()) == 1
        ), "reserve balance"
        if j == end:
            assert set(row) <= set(reserves)
        if j <= b.index(THIRD):
            assert 2 in row and set(row) <= {1, 2}
        for i in row:
            vol = reserves[i] if j == end else i * b[j - 1]
            assert 0 < vol <= 1, "reservation exceeds capacity"
            cuts.add(min(vol, 1 - vol))
    # A band ends at hi. The lowest band uses the volume closing rule.
    edges = sorted({b[-1], *(F(z[0]) for z in read(bands))}) if bands else [b[-1]]
    assert 0 < edges[0] and edges[-1] == b[-1]
    if bands:
        declared=[F(row[0]) for row in read(bands)]+[b[-1]]
        assert all(l<h for l,h in zip([F(0)]+declared,declared)), "band order"
    adaptive = hybrid(bands)
    avg = []
    for lo, hi in zip([F(0)] + edges, edges):
        loads = {
            i: (max(cap - hi, (cap // hi) * lo) if adaptive else
                cap - hi if not lo or hi <= F(1, 100) else (cap // hi) * lo)
            for i, cap in reserves.items()
            if i in p[end]
        }
        assert min(loads.values()) > 0
        avg.append(sum(q * loads[i] for i, q in p[end].items()))
    m = Model((b, p, sorted(cuts), min(avg), reserves))
    spec = Path(bounds).with_name("global-anchors")
    m.global_anchors=spec.exists()
    if os.getenv("V4_REQUIRED"):
        assert m.global_anchors, "missing global anchor rule"
    if m.global_anchors:
        tokens=spec.read_text().split()
        assert len(tokens) in (1,2) and tokens[0]=="width-scaled", "global anchor rule"
        m.anchor_scale=F(tokens[1]) if len(tokens)==2 else ONE
        assert m.anchor_scale>=0, "global anchor discount"
    m.neg_boundaries=[-v for v in b]
    m.last_large=b.index(THIRD)
    spec = Path(bounds).with_name("tiny-weights")
    factors = [tuple(map(F, r)) for r in read(spec)] if spec.exists() else []
    m.tiny_factors = {(x,y): q for x,y,q in factors}
    assert len(factors) == len(m.tiny_factors) and all(q >= 1 for x,y,q in factors), "tiny factor"
    return m


def small_allowance(shares):
    largest = max(shares)
    mean = sum(count * share for count, share in shares.items())
    discrepancy = largest - 1 + sum(largest - count for count in shares)
    return len(shares) - 1 + discrepancy / mean


def additive_bound(m, band_count):
    """Uniform ceiling from the class deficits in AH Lemmas 15, 16 and Corollary 23."""
    b, p, _, _, reserves = m
    last_large = b.index(THIRD)
    base = 6 * (last_large - 1) + 3 * len(p[len(b)]) * band_count
    if m.global_anchors:
        small = sum(small_allowance(p[j]) for j in range(last_large + 1, len(b)))
        return base + 14 - (-small // 1)
    base += sum((1 + max(p[j])) * len(p[j]) for j in range(last_large + 1, len(b)))
    if reserves != LEGACY_RESERVES:
        return base + 14
    special = F(0)
    for j in range(2, last_large + 1):
        a, d = p[j].get(1, F(0)), p[j][2]
        if a:
            lam = 5 * a / d + 5
            special = max(special, 2 * lam + 8 + lam / a)
        else:
            special = max(special, F(3))
    return base - (-special // 1)


def validate_dual(p, k, large, u, v, w):
    assert 0 <= u <= v <= 1 and 0 <= w <= 1
    if large:
        a = p[k].get(1, 0)
        d = p[k][2]
        assert u * (1 + d) + w * a >= 1, "regular singleton"
        assert u * d + v >= 1, "convenient pair"
        assert a * v + 2 * d * u + (1 - w) * d >= 1, "matched pair"
    else:
        assert u == v == 0


def weights(m, low, high, u, v, w):
    b, p, cuts, usable, reserves = m
    end = len(b)
    k = bisect_left([-z for z in b], -low)
    large = k <= b.index(THIRD)
    validate_dual(p, k, large, u, v, w)
    unit = [(HALF, w)]
    gap = []
    for j in range(2, end + 1):
        if j == k and large:
            unit.append((low, v))
            if b[j] < low:
                unit.append((b[j], u))
            gap.append((b[j], u))
            continue
        row = p[j]
        num = F(0)
        for i, q in row.items():
            vol = reserves[i] if j == end else i * b[j - 1]
            if vol > HALF:
                required = 1 if vol >= 1 - low else w
            else:
                required = 1 - w if vol <= low else 1
            num += q * required
        if j == end:
            density = num / usable
        else:
            item = (b[j], num / sum(i * q for i, q in row.items()))
            unit.append(item)
            if j >= k:
                gap.append(item)
    assert 0 <= density <= 2
    apply_anchors(m,low,high,w,unit)
    return density*m.factor(low, high), unit, gap


def apply_anchors(m,x,y,w,whole):
    rule=m.anchor(x,y)
    if rule is None:
        return
    j,g=rule
    b=m[0][j]
    d=m[1][j][2]
    beta=m.anchor_scale*(1-w)*(g-b)
    assert 0<=beta<=1-w and whole[j-1]==(b,1/(1+d)), "global anchor domain"
    low=(1-d*beta)/(1+d)
    whole[j-1]=(b,low)
    whole.append((g,low+beta))


def price(items, cap, density, minimum_sand=F(0), incumbent=F(0)):
    # Drop items which can be replaced by a smaller one with greater surplus.
    best = F(0)
    entries = []
    for size, profit in sorted(
        ((s, v - s * density) for s, v in items if s < cap), key=lambda x: (x[0], -x[1])
    ):
        if profit > best:
            entries.append((profit / size, size, profit))
            best = profit
    entries.sort(reverse=True)
    # Return max(incumbent, optimum). An incumbent need not be attainable.
    best = max(F(0), incumbent - cap * density)

    if not entries:
        return cap * density + best
    return search(tuple(entries), cap, density, minimum_sand, best)


@lru_cache(maxsize=4)
def search(entries, cap, density, minimum_sand, best):
    # Scale the surviving Fraction sizes and profits to independent integer
    # units. Strict rational capacity is then one size unit below equality.
    space = cap - minimum_sand
    size_scale = lcm(space.denominator, *(s.denominator for _, s, v in entries))
    gain_scale = lcm(best.denominator, *(v.denominator for _, s, v in entries))
    sizes = [int(s * size_scale) for _, s, v in entries]
    values = [int(v * gain_scale) for _, s, v in entries]
    peak = int(best * gain_scale)

    initial_room = int(space * size_scale) - 1
    visits = [0] * len(sizes)
    envelopes = {}

    def envelope(first):
        # Keep a prefix of the highest remaining rates on its exact gcd
        # lattice. All later types can use fluid space at the next rate.
        step = sizes[first]
        stop = first + 1
        while stop < len(sizes):
            finer = gcd(step, sizes[stop])
            if initial_room // finer > 12000:
                break
            step = finer
            stop += 1
        if initial_room // step > 12000:
            return None
        tail_value, tail_size = (
            (values[stop], sizes[stop]) if stop < len(sizes) else (0, 1)
        )
        dp = [0] * (initial_room // step + 1)
        for i in range(first, stop):
            jump = sizes[i] // step
            gain = values[i] * tail_size - tail_value * sizes[i]
            for at in range(jump, len(dp)):
                option = dp[at - jump] + gain
                if option > dp[at]:
                    dp[at] = option
        return step, tail_value, tail_size, dp

    def walk(j, room, earned):
        nonlocal peak
        if earned > peak:
            peak = earned
        while j < len(sizes):
            size, value = sizes[j], values[j]
            if room * value <= (peak - earned) * size:
                return
            visits[j] += 1
            if visits[j] == 64:
                envelopes[j] = envelope(j)
            env = envelopes.get(j)
            if env is not None:
                step, tail_value, tail_size, dp = env
                extra = dp[room // step]
                if not tail_value:
                    peak = max(peak, earned + extra)
                    return
                if room * tail_value + extra <= (peak - earned) * tail_size:
                    return
            for count in range(room // size, 0, -1):
                walk(j + 1, room - count * size, earned + count * value)
            j += 1

    walk(0, int(space * size_scale) - 1, 0)
    return cap * density + F(peak, gain_scale)


