module
public import Bank

@[expose] public section

namespace WU6
open C94 Classical
noncomputable section
set_option autoImplicit false

lemma tick_le (i k : ℕ) (x : Item) (hi : i ≤ k) : tick i x ≤ tick k x := by
  rcases hi.eq_or_lt with h|h
  · rw [h]
  unfold tick;split_ifs <;> omega

lemma subsequence {L I : List Item} (h : L.Sublist I) (i k : ℕ) (h₀ : i ≤ k) :
    L.foldl tick i ≤ I.foldl tick k := by
  induction h generalizing i k with
  | slnil => exact h₀
  | cons x _ ih =>
    rw [List.foldl_cons];apply ih;unfold tick;split <;> omega
  | cons_cons x _ ih =>
    rw [List.foldl_cons,List.foldl_cons];exact ih _ _ (tick_le i k x h₀)


inductive Pairs : ℕ → List Item → Prop where
  | nil : Pairs 0 []
  | next {l a n J} (hl : accepts true l) (ha : accepts false a)
      (h : Pairs n J) : Pairs (n+1) (l :: a :: J)

lemma even_pairs {n : ℕ} {J : List Item} (h : Pairs n J) (i : ℕ) (hi : i%2 = 0) :
    J.foldl tick i = i+2*n := by
  induction h generalizing i with
  | nil => simp
  | @next l a n J hl ha _ ih =>
    have ho : (i+1)%2 ≠ 0 := by omega
    rw [List.foldl_cons,List.foldl_cons,show tick i l = i+1 by simp [tick,hi,hl],
        show tick (i+1) a = i+1+1 by simp [tick,ho,ha],ih _ (by omega)]
    omega

lemma pair_count {n : ℕ} {J I : List Item} (h : Pairs n J) (hs : J.Sublist I) :
    n ≤ 90*count I + 89 := by
  have he := subsequence hs 0 0 le_rfl
  rw [even_pairs h 0 rfl] at he
  unfold count
  omega

end
end WU6
