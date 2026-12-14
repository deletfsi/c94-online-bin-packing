module
-- A repeating instruction sequence, indexed only by the accepted subsequence.
public import BinLift

@[expose] public section

namespace WU6
open C94 Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option autoImplicit false

inductive Bundle | p | q | u | v deriving DecidableEq
inductive Job | start (z : Bundle) | put | pass deriving DecidableEq
abbrev Move := Bool × Job
abbrev Tasks := List Move
def units : Bool → ℕ | true => 700021 | false => 300021
def reserve : Bundle → ℕ
  | .p => 1600084
  | .q => 1400042
  | .u => 1700063
  | .v => 2000084
def size (k : ℕ) : ℝ := k / 2100000
def fake (z : Bundle) : Item :=
  ⟨size (reserve z),by cases z <;> norm_num [size,reserve], by cases z <;> norm_num [size,reserve]⟩
def accepts (b : Bool) (x : Item) : Prop :=
  (if b then (1:ℝ)/3 else 1/7) < x.size ∧ x.size ≤ size (units b)

def need : Tasks → ℕ
  | [] => 0
  | (b,j)::l => match j with
    | .start _ => 0
    | .put => units b + need l
    | .pass => need l
def good : Tasks → Bool
  | [] => true
  | (b,j)::l => (decide (b = decide (l.length % 2 = 1)) &&
    (match j with | .start z => decide (units b + need l ≤ reserve z) | _ => true)) && good l

open Job Bundle in
def program : Tasks :=
  let up : Tasks := [(true,start u),(false,put),(true,put),(false,start p),
    (true,put),(false,put),(true,pass),(false,put)]
  let uq : Tasks := [(true,start u),(false,put),(true,put),(false,pass),
    (true,start q),(false,pass),(true,put),(false,pass)]
  let vs : Tasks := [(true,start v),(false,put),(true,put),(false,put)]
  let group := up ++ up ++ up ++ uq
  group ++ group ++ (List.replicate 29 vs).flatten

theorem verified : good program = true ∧ program.length = 180 ∧ need program = 0 := by
  decide +kernel

structure Cursor where
  todo : Tasks
  done : ℕ

def Cursor.ok (s : Cursor) := good s.todo = true ∧ 0 < s.todo.length ∧ s.todo.length ≤ 180
def Cursor.rank (s : Cursor) := (180*s.done + 180) - s.todo.length
def beginAt (n : ℕ) : Cursor := ⟨program,n⟩
def advance (l : Tasks) (n : ℕ) : Cursor :=
  if l = [] then beginAt (n+1) else ⟨l,n⟩

theorem begin_ok (n : ℕ) : (beginAt n).ok := by
  simp [Cursor.ok,beginAt,verified.1,verified.2.1]
theorem adv_need (l : Tasks) (n : ℕ) : need (advance l n).todo = need l := by
  unfold advance
  split
  · subst l; exact verified.2.2
  · rfl

lemma tail_ok (b : Bool) (j : Job) (l : Tasks) (n : ℕ) (h : (Cursor.mk ((b,j)::l) n).ok) :
    b = decide (l.length % 2 = 1) ∧
    (∀ z, j = .start z → units b + need l ≤ reserve z) ∧
    (advance l n).ok ∧ (advance l n).rank = (Cursor.mk ((b,j)::l) n).rank + 1 := by
  simp only [Cursor.ok,good,Bool.and_eq_true,decide_eq_true_eq,List.length_cons] at h
  refine ⟨h.1.1.1,?_,?_,?_⟩
  · intro z he
    subst j; exact of_decide_eq_true h.1.1.2
  · unfold advance
    split
    · exact begin_ok _
    · exact ⟨h.1.2,List.length_pos_of_ne_nil (by assumption), by simp;omega⟩
  · simp only [Cursor.rank,advance,beginAt,List.length_cons]
    split
    · subst l;simp only [List.length_nil,verified.2.1];omega
    · dsimp only;omega

def tick (i : ℕ) (x : Item) := if accepts (decide (i%2 = 0)) x then i+1 else i

lemma tick_cons (b : Bool) (j : Job) (l : Tasks) (n : ℕ) (x : Item)
    (h : (Cursor.mk ((b,j)::l) n).ok) :
    let i := (Cursor.mk ((b,j)::l) n).rank
    tick i x = if accepts b x then i+1 else i := by
  have he := (tail_ok b j l n h).1
  have hl := h.2.2
  simp only [List.length_cons] at hl
  have eq : ((Cursor.mk ((b,j)::l) n).rank % 2 = 0) = (l.length % 2 = 1) := by
    simp only [Cursor.rank,List.length_cons];apply propext; omega
  simp only [tick,eq,← he]

def emit (j : Job) (x : Item) : List Item := match j with
  | .start z => [fake z]
  | .pass => [x]
  | .put => []

end
end WU6
