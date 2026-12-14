module
public import Necessary

@[expose] public section

namespace C94.Obstruction
open C94.Cert C94.Temporal.Num C94.Temporal.Speed
set_option autoImplicit false
structure Tag where
  j : Nat
  size : F
  lb : F
abbrev Pattern := List Tag
noncomputable def tagOK (e : Tag) : Bool :=
  Nat.ble 2 e.j && Nat.ble e.j 983 && lt (0,0) e.size && le e.size (1,0) &&
  lt (edge e.j) e.size && le e.size (edge (e.j-1)) &&
  (if e.j ≤ 342 then
    lt (edge (e.j-1)) (1,1) && le e.lb (divF (portion e.j) (plus (1,0) (portion e.j)))
   else le e.lb (mass e.j))
def bigF : F := (5000001,9999999)
def sumF (f : Tag → F) : Pattern → F
  | [] => (0,0)
  | e::l => plus (f e) (sumF f l)
noncomputable def rowOK' (r : F) (l : Pattern) : Bool :=
  le (plus bigF (sumF Tag.size l)) (1,0) &&
  lt r (plus (1,0) (sumF Tag.lb l)) && l.all tagOK
def apart (a b : Pattern) : Bool :=
  a.all fun x => b.all fun y => !Nat.beq x.j y.j
def separated : List Pattern → Bool
  | [] => true
  | a::l => l.all (apart a) && separated l
end C94.Obstruction
