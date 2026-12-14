module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open C94.Cert Num Reduced Eval
set_option autoImplicit false
def subF (x y : F) := (x.1*(y.2+1)-y.1*(x.2+1),(x.2+1)*(y.2+1)-1)
def divF (x y : F) := ofRaw (x.1*(y.2+1),(x.2+1)*y.1)
def chk (b : Bound) (s y : F) :=
  coversN b s (scale*y.1*(s.2+1)) (y.2+1)
def hg (p : Record) (b : Parcel) : Bool :=
  chk b.whole (1,1) p.w && (if p.active then tab.all fun a =>
    le a.1 (1,0) && chk b.whole (subF (1,0) a.1) (plus p.w a.2) else true)
def th (p : Record) (b : Parcel) : Bool :=
  if p.k = 0 then le p.y (1,2) else
    Nat.ble 2 p.k && Nat.ble p.k 342 && lt (edge p.k) (half p) && le (half p) (edge (p.k-1)) &&
    chk b.whole (edge p.k) p.u && chk b.gap (edge p.k) p.u && chk b.whole p.x p.v
def sg (p : Record) := subF (1,0) (plus p.y (edge (p.a-1)))
def delta (p : Record) := times (subF (1,0) p.w) (subF (sg p) (edge p.a))
def ba (p : Record) := divF (subF (1,0) (times (portion p.a) (delta p))) (plus (1,0) (portion p.a))
def ac (p : Record) (b : Parcel) : Bool :=
  if p.a = 0 then true else
    le (plus p.y (edge (p.a-1))) (1,0) && le p.w (1,0) && le (edge p.a) (sg p) &&
    le (times (portion p.a) (delta p)) (1,0) &&
    chk b.whole (edge p.a) (ba p) && chk b.whole (sg p) (plus (ba p) (delta p)) &&
    le (half p) (edge p.a)
def densityF (p : Record) :=
  let a := selectP (half p) tinyChart.data
  times p.f (ofRaw (billN p a, a.den*(p.w.2+1)))
def extra (p : Record) (b : Parcel) : Bool :=
  decide (p.y = b.y) &&
  le (times (densityF p) (scale,0)) (b.whole.density,0) &&
  le (times (densityF p) (scale,0)) (b.gap.density,0) &&
  hg p b && th p b && ac p b
end C94.Temporal.Speed
