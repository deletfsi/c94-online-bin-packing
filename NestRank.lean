module
-- One auxiliary counter certifies either choice of the leading item.
public import NestGain

@[expose] public section

namespace WUChannel.Slots
open C94 Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000

def takeNext (i : ℕ) (x : Item) : ℕ :=
  if (if i%2 = 0 then H x ∨ L x else A x) then i+1 else i

def value (o m : ℕ) :=
  if o%4 = 0 then 6*(o/4)+m else 6*(o/4) + 2*(o%4-1) + 2*(m/2) + 1

lemma track (o m : ℕ) (x : Item) :
    takeNext (value o m) x ≤
    if seek (o%4) x then value (o+1) m else value o (WU6.tick m x) := by
  have ht : WU6.tick m x = if (if m%2 = 0 then L x else A x) then m+1 else m := by
    by_cases h : m%2 = 0 <;> simp [WU6.tick,L,A,h]
  have hHA : H x → ¬ A x := by intro h a; linarith [h.1,Asize x a]
  rw [ht]
  by_cases ho : o%4 = 0
  · have hh : (value o m)%2 = m%2 := by unfold value;split_ifs; omega
    rw [takeNext,hh,seek,ite_eq_left ho]
    unfold value
    split_ifs <;> first | omega | tauto
  · have hh : (value o m)%2 ≠ 0 := by unfold value;split_ifs; omega
    simp only [takeNext,hh,seek,ho,↓reduceIte]
    unfold value
    split_ifs <;> omega

lemma monotone_next {i j : ℕ} (x : Item) (h : i ≤ j) : takeNext i x ≤ takeNext j x := by
  rcases h.eq_or_lt with he|he
  · rw [he]
  unfold takeNext;split_ifs <;> omega

def mark (s : Memory) := value (rank s) (s.rest.foldl WU6.tick 0)
lemma mark_step (s : Memory) (x : Item) (h : safe s) :
    takeNext (mark s) x ≤ mark (step s x) := by
  unfold mark
  rw [rank_step s x h,advance]
  refine le_trans (track _ _ _) ?_
  have hp : rank s % 4 = s.front.length := by unfold rank;have := h.1;omega
  rw [hp]
  unfold step
  split
  · split <;> exact le_rfl
  · simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,le_refl]

lemma mark_run (I : List Item) : I.foldl takeNext 0 ≤ mark (alg.run I) := by
  induction I using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton I x ih =>
    rw [Constant94a.OnlineAlg.run_append_single,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact le_trans (monotone_next _ ih) (mark_step _ _ (alg.inv_run I))

lemma subseq {L I : List Item} (h : L.Sublist I) (i k : ℕ) (h₀ : i ≤ k) :
    L.foldl takeNext i ≤ I.foldl takeNext k := by
  induction h generalizing i k with
  | slnil => exact h₀
  | cons x _ ih =>
    rw [List.foldl_cons];apply ih;unfold takeNext;split_ifs <;> omega
  | cons_cons x _ ih =>
    rw [List.foldl_cons,List.foldl_cons];exact ih _ _ (monotone_next x h₀)

inductive Mixed : ℕ → List Item → Prop where
  | nil : Mixed 0 []
  | next {x a n J} (hx : H x ∨ L x) (ha : A a)
      (h : Mixed n J) : Mixed (n+1) (x :: a :: J)

lemma scan {n : ℕ} {J : List Item} (h : Mixed n J) (i : ℕ) (hi : i%2 = 0) :
    J.foldl takeNext i = i+2*n := by
  induction h generalizing i with
  | nil => simp
  | @next l a n J hl ha _ ih =>
    have ho : (i+1)%2 ≠ 0 := by omega
    rw [List.foldl_cons,List.foldl_cons,show takeNext i l = i+1 by simp [takeNext,hi,hl],
        show takeNext (i+1) a = i+1+1 by simp [takeNext,ho,ha],ih _ (by omega)]
    omega

theorem mixed_count {n : ℕ} {J I : List Item} (h : Mixed n J) (hs : J.Sublist I) :
    n ≤ 3*count I + 90*WU6.count (alg.run I).rest + 91 := by
  have h1 : J.foldl takeNext 0 ≤ mark (alg.run I) := (subseq hs 0 0 le_rfl).trans (mark_run I)
  rw [scan h 0 rfl] at h1
  change 0+2*n ≤ value (rank (alg.run I)) _ at h1
  rw [rank_run] at h1
  unfold count WU6.count
  unfold value at h1
  split_ifs at h1 <;> omega
end
end WUChannel.Slots
