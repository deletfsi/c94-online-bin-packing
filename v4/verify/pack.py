"""One-pass rational implementation of the revised table, derived from
Will Kirschenman, verify/simulate.py (MIT). Modified 2026-12-13, priority for ordinary positives.
This is a reference executable. The Lean theorem concerns the formal step function.
"""

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from fractions import Fraction as F
from pathlib import Path
import sys
from exact import model, read, HALF, THIRD


@dataclass(eq=False)
class Container:
    cls: int
    kind: int
    volume: F
    state: str
    load: F = F(0)
    count: int = 0
    bin: int = -1

    def add(self, s):
        self.load += s
        self.count += 1
        assert self.load <= self.volume


class Packing:
    def __init__(self, m, bands):
        self.m = m
        self.b, self.p, self.cuts, self.usable, self.reserves = m
        self.neg_bounds = [-v for v in self.b]
        self.large = self.b.index(THIRD)
        self.end = len(self.b)
        self.bands = bands + [self.b[-1]]
        self.counts = defaultdict(Counter)
        self.open = {}
        self.declared = defaultdict(list)
        self.bins = []
        self.single = {}
        self.lone_negatives = 0

    def choose(self, condition, best=False):
        pool = (c for c in self.single.values() if condition(c))
        return (
            max(pool, key=lambda c: c.volume, default=None)
            if best
            else next(pool, None)
        )

    def place(self, c, friend):
        if friend is None:
            c.bin = len(self.bins)
            self.bins.append([c])
            self.single[c.bin] = c
            self.lone_negatives += (c.volume <= HALF)
        else:
            assert friend.bin in self.single and c.volume + friend.volume <= 1
            assert (friend.volume > HALF) != (c.volume > HALF)
            c.bin = friend.bin
            self.bins[c.bin].append(c)
            del self.single[c.bin]
            self.lone_negatives -= (friend.volume <= HALF)
            if friend.state == "temporary":
                friend.state = "regular"

    def quota(self, j):
        counts = self.counts[j]
        return int(sum(counts.values()) * self.p[j][2]) - counts[2]

    def promote(self, c, state, volume=None):
        assert c.state == "temporary"
        self.lone_negatives -= 1
        c.kind = 2
        c.volume = volume if volume is not None else 2 * self.b[c.cls - 1]
        c.state = state
        self.counts[c.cls][1] -= 1
        self.counts[c.cls][2] += 1
        if state == "declared":
            self.declared[c.cls].append(c)

    def ordinary(self, s, j):
        end = self.end
        band = bisect_left(self.bands, s) if j == end else None
        key = (j, band)
        cc = self.counts[key]
        c = self.open.get(key)
        if c is None:
            i = next(
                i for i, q in sorted(self.p[j].items()) if cc[i] <= q * sum(cc.values())
            )
            cap = self.reserves[i] if j == end else i * self.b[j - 1]
            c = Container(j, i, cap, "ordinary")
            if cap > HALF and not self.lone_negatives:
                friend = None
            elif cap > HALF:
                friend = self.choose(
                    lambda a: a.volume <= 1 - cap and a.state != "temporary", True
                )
                if friend is None:
                    friend = self.choose(
                        lambda a: a.volume <= 1 - cap and a.state == "temporary", True
                    )
            else:
                friend = self.choose(lambda a: HALF < a.volume <= 1 - cap)
                if friend is None:
                    friend = self.choose(
                        lambda a: (
                            a.state == "temporary"
                            and 2 * self.b[a.cls - 1] <= 1 - cap
                            and self.quota(a.cls) > 0
                        ),
                        True,
                    )
                    if friend:
                        self.promote(friend, "declared", friend.volume + self.b[friend.cls-1])
            self.place(c, friend)
            cc[i] += 1
            self.open[key] = c
        c.add(s)
        if j < end:
            closed = c.count == c.kind
        else:
            hi = self.bands[band]
            lo = self.bands[band-1] if band else F(0)
            count = c.volume // hi
            if lo * count > c.volume - hi:
                closed = c.count == count
            else:
                closed = c.load > c.volume - hi
        if closed:
            del self.open[key]
        return c

    def add(self, s):
        assert 0 < s <= 1
        j = bisect_right(self.neg_bounds, -s)
        if j == 1:
            c = Container(j, 1, s, "huge")
            self.place(c, self.choose(lambda a: a.volume <= 1 - s, True) if self.lone_negatives else None)
            c.add(s)
        elif j > self.large:
            c = self.ordinary(s, j)
        elif self.declared[j]:
            c = self.declared[j].pop()
            c.add(s)
            c.state = "regular"
        elif self.quota(j) == 0:
            friend = self.choose(lambda a: HALF < a.volume <= 1 - s, True)
            c = Container(j, 1, s, "regular" if friend else "temporary")
            self.place(c, friend)
            self.counts[j][1] += 1
            c.add(s)
        else:
            assert self.quota(j) > 0
            vol = self.b[j-1] + s
            friend = self.choose(lambda a: a.volume <= 1 - vol)
            temp = (
                None
                if friend
                else self.choose(lambda a: a.cls == j and a.state == "temporary", True)
            )
            if temp:
                c = temp
                self.promote(c, "regular", vol)
            else:
                c = Container(j, 2, vol, "declared")
                self.declared[j].append(c)
                self.place(c, friend)
                self.counts[j][2] += 1
            c.add(s)
        bin_ = self.bins[c.bin]
        assert sum(a.load for a in bin_) <= sum(a.volume for a in bin_) <= 1
        return c.bin, j


def machine():
    p=Path(__file__).resolve().parents[1]/'certificate'
    m=model(p/'bounds',p/'proportions',p/'bands')
    assert (p/'closure').read_text().strip()=='hybrid-uniform'
    return Packing(m,[F(row[0]) for row in read(p/'bands')])


def pack_stdin():
    if not __debug__:
        raise RuntimeError("enable assertions")
    a=machine()
    n=0
    print('index,size,class,bin',flush=True)
    for line in sys.stdin:
        for token in line.split():
            size=F(token)
            if not 0<size<=1:
                raise ValueError('size must be in (0,1]')
            b,j=a.add(size)
            n+=1
            print(n,size,j,b+1,sep=',',flush=True)
    print(f'{n} items, {len(a.bins)} bins',file=sys.stderr)


if __name__=='__main__':
    pack_stdin()
