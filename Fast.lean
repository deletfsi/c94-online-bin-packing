module
public import C94.FinalCheck

@[expose] public section

namespace C94.Temporal.Speed
open C94.Cert Num Reduced
set_option autoImplicit false
structure Piece where
  hi : F
  den : Nat
  l : Nat
  r : Nat
  l' : Nat
  r' : Nat
structure Column where
  j : Nat
  sz : F
  data : List Piece
def half (p : Record) : F := times (plus p.x p.y) (1,1)
def selectP (t : F) : List Piece → Piece
  | [] => ⟨(0,0),0,0,0,0,0⟩
  | c::cs => if lt t c.hi then c else selectP t cs
def ln (on : Bool) (a : Piece) := if on then a.l' else a.l
def rn (on : Bool) (a : Piece) := if on then a.r' else a.r
def billN (p : Record) (a : Piece) : Nat :=
  ln p.active a * (p.w.2+1-p.w.1) + rn p.active a * p.w.1
def coversN (b : Bound) (s : F) (z d : Nat) : Bool :=
  let x := z - b.density * s.1 * d
  Nat.beq x 0 || b.options.any fun e =>
    Nat.ble x (e.2.2 * (s.2+1) * d) && Nat.ble (e.1*(s.2+1)) (e.2.1*s.1)
def low (p : Record) (b : Parcel) (c : Column) : Bool :=
  let t := half p
  if Nat.beq p.k c.j || Nat.beq p.a c.j then true else
    let a := selectP t c.data
    let z := scale * billN p a * (c.sz.2+1)
    let d := a.den * (p.w.2+1)
    coversN b.whole c.sz z d &&
      (!lt c.sz t || coversN b.gap c.sz z d)
def batch (cs : List Column) : List Record → List Parcel → Bool
  | [],[] => true
  | p::ps,b::bs => cs.all (low p b) && batch cs ps bs
  | _,_ => false
end C94.Temporal.Speed
