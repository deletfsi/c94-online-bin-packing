module
-- Charging over a whole cycle and a partially consumed cycle.
public import Stream
public import C94.MainTheorem

@[expose] public section

namespace WU6
open C94 Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
def gain : ℝ := 16519227/12500000
def charge (lo : Bool → ℝ) (m : Move) := if m.2 = .pass then 0 else lo m.1
def debit (w : Item → ℝ) (m : Move) := match m.2 with
  | .start z => w (fake z)
  | _ => 0
def total (f : Move → ℝ) (l : Tasks) := (l.map f).sum
def remain (lo : Bool → ℝ) (w : Item → ℝ) (l : Tasks) := total (charge lo) l - total (debit w) l
def Enough (w : Item → ℝ) (lo : Bool → ℝ) : Prop :=
  (∀ b, 0 ≤ lo b) ∧ (∀ b x, accepts b x → lo b ≤ w x) ∧
  (∀ z, 0 ≤ w (fake z) ∧ w (fake z) ≤ 1) ∧
  gain + (6*w (fake .p) + 2*w (fake .q) + 8*w (fake .u) + 29*w (fake .v)) ≤
    84 * (lo true + lo false)

lemma total_app (f : Move → ℝ) (l r : Tasks) :
    total f (l++r) = total f l + total f r := by simp [total]
lemma total_reps (f : Move → ℝ) (l : Tasks) (n : ℕ) :
    total f (List.replicate n l).flatten = n * total f l := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,total_app,ih];push_cast;ring

open Job Bundle in
lemma cycle_sum (f : Move → ℝ) :
    total f program =
    6*f (false,start p) + 2*f (true,start q) + 8*f (true,start u) + 29*f (true,start v) +
    45*f (true,put) + 78*f (false,put) + 6*f (true,pass) + 6*f (false,pass) := by
  simp only [program,total_app,total_reps]
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  push_cast
  ring

lemma cycle_paid {w : Item → ℝ} {lo : Bool → ℝ} (h : Enough w lo) :
    gain ≤ remain lo w program ∧ total (debit w) program ≤ 45 := by
  rw [remain,cycle_sum,cycle_sum]
  simp [charge,debit]
  constructor
  · linarith only [h.2.2.2]
  · linarith only [(h.2.2.1 .p).2,(h.2.2.1 .q).2,(h.2.2.1 .u).2,(h.2.2.1 .v).2]

def suffix (l : Tasks) : Prop := ∃ a, program = a ++ l
theorem suffix_run (B : OnlineAlg) (I : List Item) : suffix (finalState B I).pos.todo := by
  induction I using List.reverseRecOn with
  | nil => exact ⟨[],rfl⟩
  | append_singleton I x ih =>
    rw [(step_fields B I x).1]
    generalize (finalState B I).pos = c at *
    rcases c with ⟨l,n⟩
    cases l with
    | nil => exact ih
    | cons m l =>
      obtain ⟨b,j⟩ := m
      simp only [next]
      split
      · unfold advance
        split
        · exact ⟨[],rfl⟩
        · obtain ⟨a,ha⟩ := ih
          exact ⟨a++[(b,j)],by rw [List.append_assoc];exact ha⟩
      · exact ih

variable {w : Item → ℝ} {lo : Bool → ℝ}
lemma rem_le (h : Enough w lo) {l : Tasks} (hs : suffix l) :
    remain lo w l ≤ remain lo w program + 45 := by
  obtain ⟨a,ha⟩ := hs
  have hn : 0 ≤ total (charge lo) a := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hy
    unfold charge;split
    · exact le_rfl
    · exact h.1 _
  have hd : 0 ≤ total (debit w) l := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hy
    unfold debit;split
    · exact (h.2.2.1 _).1
    · exact le_rfl
  have hc := congrArg (total (charge lo)) ha
  rw [total_app] at hc
  unfold remain
  linarith only [hc,hn,hd,(cycle_paid h).2]

lemma next_price (c : Cursor) (x : Item) (h : Enough w lo) :
    weightOf w (next c x).2 + gain * (next c x).1.done + remain lo w c.todo ≤
    w x + gain * c.done + remain lo w (next c x).1.todo := by
  rcases c with ⟨l,n⟩
  cases l with
  | nil => simp [next,weightOf]
  | cons m l =>
    obtain ⟨b,j⟩ := m
    simp only [next]
    split
    · rename_i hx
      have h1 : weightOf w (emit j x) + remain lo w ((b,j)::l) ≤ w x + remain lo w l := by
        have he : remain lo w ((b,j)::l) = charge lo (b,j) - debit w (b,j) + remain lo w l := by
          simp only [remain,total,List.map_cons,List.sum_cons];ring
        rw [he]
        cases j <;> simp [charge,debit,weightOf,emit] <;> linarith only [h.2.1 b x hx]
      unfold advance
      split
      · subst l
        change weightOf w (emit j x) + gain * ((n+1:ℕ):ℝ) + _ ≤ w x + gain * n + remain lo w program
        rw [show remain lo w [] = 0 from by simp [remain,total]] at h1
        push_cast;linarith only [h1,(cycle_paid h).1]
      · dsimp only;linarith only [h1]
    · simp [weightOf]

theorem net (B : OnlineAlg) (I : List Item) (h : Enough w lo) :
    weightOf w (finalState B I).input + gain * count I ≤ weightOf w I + 45 := by
  have bound (J : List Item) :
      weightOf w (finalState B J).input + gain * (finalState B J).pos.done + remain lo w program ≤
      weightOf w J + remain lo w (finalState B J).pos.todo := by
    induction J using List.reverseRecOn with
    | nil =>
      change weightOf w [] + gain * ((0:ℕ):ℝ) + _ ≤ weightOf w [] + remain lo w program
      simp
    | append_singleton J x ih =>
      have hp := next_price (finalState B J).pos x h
      rw [(step_fields B J x).1,(step_fields B J x).2]
      simp only [weightOf,List.map_append,List.sum_append,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil] at ih hp ⊢
      linarith only [hp,ih]
  rw [complete B]
  linarith only [bound I,rem_le h (suffix_run B I)]
end
end WU6
