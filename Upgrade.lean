module
-- WU. Every price satisfying the bin bound can be raised on the whole upper half.
public import C94.MainTheorem

@[expose] public section

namespace WUChannel
open Classical C94
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev BinList := List (List Item)
def limit : ℝ := 1569206000001/1000000000000
def fitsPrice (w : Item → ℝ) := ∀ b, load b ≤ 1 → weightOf w b ≤ limit
def positive (w : Item → ℝ) (x : Item) := max (w x) 0
def raise (w : Item → ℝ) (x : Item) :=
  if 1/2 < x.size then max (positive w x) (limit/2) else positive w x

lemma raised (w : Item → ℝ) (x : Item) : w x ≤ raise w x := by
  unfold raise positive;split <;> simp
lemma raised_nonneg (w : Item → ℝ) (x : Item) : 0 ≤ raise w x := by
  unfold raise positive;split <;> simp
lemma raised_huge (w : Item → ℝ) {x : Item} (h : 1/2 < x.size) : limit/2 ≤ raise w x := by
  rw [raise,ite_eq_left h];exact le_max_right _ _

lemma sum_cons (w : Item → ℝ) (x : Item) (xs : List Item) :
    weightOf w (x :: xs) = w x + weightOf w xs := by simp [weightOf]
lemma sum_app (w : Item → ℝ) (xs ys : List Item) :
    weightOf w (xs ++ ys) = weightOf w xs + weightOf w ys := by simp [weightOf]
lemma positive_part (w : Item → ℝ) (b : List Item) :
    ∃ c, load c ≤ load b ∧ weightOf (positive w) b = weightOf w c := by
  induction b with
  | nil => exact ⟨[],le_rfl,rfl⟩
  | cons x b ih =>
    obtain ⟨c,hc,he⟩ := ih
    rw [load_cons,sum_cons,he,positive]
    rcases le_total (w x) 0 with h | h
    · exact ⟨c,by linarith [x.pos],by rw [max_eq_right h,zero_add]⟩
    · exact ⟨x::c,by rw [load_cons];linarith,by rw [max_eq_left h,sum_cons]⟩

theorem upgrade {w : Item → ℝ} (p : fitsPrice w) : fitsPrice (raise w) := by
  have hp : fitsPrice (positive w) := by
    intro b hb
    obtain ⟨c,hc,he⟩ := positive_part w b
    rw [he];exact p _ (hc.trans hb)
  intro b hb
  by_cases h : ∀ x ∈ b, raise w x = positive w x
  · unfold weightOf
    rw [List.map_congr_left h];exact hp _ hb
  push Not at h
  obtain ⟨x,hx,hh⟩ := h
  have hg : 1/2 < x.size := by by_contra a;exact hh (by rw [raise,ite_eq_right a])
  have he : raise w x = limit/2 := by
    rw [raise,ite_eq_left hg] at hh ⊢
    exact max_eq_right (le_of_not_ge fun h' => hh (max_eq_left h'))
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
  have hperm : (l ++ x::r).Perm (x :: (l++r)) := List.perm_middle
  rw [load_perm hperm,load_cons] at hb
  rw [weightOf_perm _ hperm,sum_cons,he]
  have ht : ∀ y ∈ l++r, raise w y = positive w y := by
    intro y hy
    have hy' : y.size ≤ load (l++r) := by
      obtain ⟨a,c,he'⟩ := List.append_of_mem hy
      rw [he',load_append,load_cons]
      linarith [load_nonneg a,load_nonneg c]
    rw [raise,ite_eq_right (by linarith : ¬1/2 < y.size)]
  have he' : weightOf (raise w) (l++r) = weightOf (positive w) (l++r) := by
    unfold weightOf;rw [List.map_congr_left ht]
  rw [he']
  have hd := hp ((l++r)++(l++r)) (by rw [load_append];linarith)
  rw [sum_app] at hd
  linarith
end
end WUChannel
