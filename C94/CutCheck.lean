module
-- Check that every fixed reservation has its change of price at an endpoint.
public import C94.Records
public import C94.RowFacts

@[expose] public section

namespace C94.Temporal.Num
open Classical Finset C94.Cert

def Tree.has (z : F) : Tree → Bool
  | .nil => false
  | .node l p r => if eq z p.y then true else if lt z p.y then l.has z else r.has z

def point (z : F) : Bool := Nat.beq z.1 0 || records.has z
def test (a : F) : Bool :=
  le a (1,0) && (if le a (1,1) then point a else point (a.2+1-a.1,a.2))
def keys (j : ℕ) := (classRow j).2.map (·.1)
def tiny (i : ℕ) := ofRaw (resL.getD (i-1) (0,1))
def small (j i : ℕ) := times (i,0) (edge (j-1))
def checkBnds : Bool := (List.range' 1 983).all (fun j => point (edge j))
def checkPa : Bool := (List.range' 2 341).all (fun j => test (small j 2))
def checkSm : Bool := (List.range' 343 641).all (fun j => (keys j).all (fun i => test (small j i)))
def checkTi : Bool := (keys 984).all (fun i => test (tiny i))

set_option maxHeartbeats 0
set_option maxRecDepth 200000

set_option Elab.async false
def checkBT := (bL.drop 1).all (fun b => point (ofRaw b))
def checkPT := ((bL.drop 1).take 341).all (fun b => test (times (2,0) (ofRaw b)))
def checkST := (((propL.drop 341).take 641).zip (bL.drop 342)).all (fun uv =>
  uv.1.2.2.all (fun e => test (times (e.1,0) (ofRaw uv.2))))

theorem bnds_check : checkBT = true := by decide +kernel
theorem pair_check : checkPT = true := by decide +kernel
theorem tiny_check : checkTi = true := by decide +kernel
theorem sm_check : checkST = true := by decide +kernel
end C94.Temporal.Num
