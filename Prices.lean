module
public import Chart

@[expose] public section

namespace C94.Temporal.Speed
open C94.Cert Num Reduced Eval
set_option autoImplicit false
set_option maxHeartbeats 0
abbrev MarkF := F × F
def tab : List MarkF := [
 ((49,99),(441,49999)),((29,59),(819,49999)),((4773,9999),(1197,49999)),
 ((47,99),(1512,49999)),((7,14),(1701,49999)),((11,23),(2500,49999)),
 ((9,19),(3100,49999)),((69,159),(4400,49999)),((41,99),(5750,49999)),((753,1999),(7950,49999))]
def top (f : MarkF → F) : List MarkF → F
  | [] => (0,0)
  | a::l => let x := f a; let y := top f l; if le y x then x else y
def sw (v : ℕ → F) (f : F → F) : Shares → F
  | [] => (0,0)
  | e::l => plus (times (ofRaw (e.2.1,e.2.2.1)) (f (v e.1))) (sw v f l)
def tip (x : F) := top (fun a => if lt (1,0) (plus x a.1) then a.2 else (0,0)) tab
def charge (t : F) (on right : Bool) (x : F) : F :=
  if lt (1,1) x then
    if le (1,0) (plus t x) then (1,0) else
    plus (if right then (1,0) else (0,0)) (if on then tip x else (0,0))
  else if le x t && right then (0,0) else (1,0)
structure Model where
  l : Shares
  v : ℕ → F
  den : F
  rebate : Bool
def cutF (m : Model) (t : F) : F :=
  let x := sw m.v (fun v => if le v t then (1,0) else (0,0)) m.l
  top (fun a =>
    let y := sw m.v (fun v => if lt t v && le v a.1 then (1,0) else (0,0)) m.l
    let u := times a.2 x
    let z := times (11,19) y
    if le u z then u else z) tab
def stable (t h v : F) : Bool :=
  (le v t || le h v) && (le (1,0) (plus t v) || le (plus h v) (1,0))
def payOK (m : Model) (t : F) (a : Piece) (on : Bool) : Bool :=
  let sub := if m.rebate && on then cutF m t else (0,0)
  let matches' (r : Bool) (n : Nat) :=
    eq (plus (times m.den (ofRaw (n,a.den))) sub) (sw m.v (charge t on r) m.l)
  matches' false (ln on a) && matches' true (rn on a)
def segOK (m : Model) : F → List Piece → Bool
  | t,[] => eq t (1,1)
  | t,a::as => Nat.blt 0 a.den && m.l.all (fun e => Nat.beq e.2.1 0 || stable t a.hi (m.v e.1)) &&
      payOK m t a false && payOK m t a true && segOK m a.hi as
def vv (j i : Nat) := if j = 984 then ofRaw (resL.getD (i-1) (0,1)) else times (i,0) (edge (j-1))
def pairList (d : F) : Shares := [(1,d.2+1-d.1,d.2+1,0),(2,d.1,d.2+1,0)]
def tinyF : F := (1750699999999999880109,2747208944194742647899)
def model (j : Nat) : Model :=
  if j ≤ 342 then ⟨pairList (portion j), vv j, plus (1,0) (portion j),false⟩
  else ⟨items j,vv j,if j = 984 then tinyF else sw (fun i => (i,0)) id (items j),true⟩
def columnOK (c : Column) : Bool :=
  let m := model c.j
  (if c.j ≤ 342 then le (portion c.j) (1,0) else true) &&
    lt (0,0) m.den && segOK m (0,0) c.data
def standardOK (c : Column) : Bool := eq c.sz (edge c.j) && columnOK c
end C94.Temporal.Speed
