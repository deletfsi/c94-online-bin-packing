module
-- Lift a certified integer instance to the actual proxy menu whenever
-- a pointwise upper cover has been proved.
public import C94.Branch

@[expose] public section

namespace C94.Temporal.Reduced
open Classical Finset
noncomputable section
set_option maxHeartbeats 1000000

def profit (D : ℕ) (z : Proxy) : ℝ := scale*z.2-D*z.1
def superior (D : ℕ) (e : Entry) (z : Proxy) : Prop :=
   (e.1:ℝ)/e.2.1 ≤ z.1 ∧ profit D z ≤ e.2.2

def Covers (b : Bound) (S : Finset Proxy) (ρ : ℝ) : Prop :=
  ρ*scale ≤ b.density ∧ ∀ z ∈ S, 0 ≤ z.1 ∧ (profit b.density z ≤ 0 ∨
    ∃ e ∈ b.options, superior b.density e z)

/-- Use each reduced entry for all proxies it dominates, then recurse. -/
lemma assign (D : ℕ) (S : Finset Proxy) (es : List Entry)
    (hc : ∀ z ∈ S, 0 ≤ z.1 ∧ (profit D z ≤ 0 ∨ ∃ e ∈ es, superior D e z))
    (m : Proxy → ℕ) :
    ∃ ms : List ℕ, listCapInt es ms ≤ ∑ z ∈ S, (m z:ℝ)*z.1 ∧
      (∑ z ∈ S, (m z:ℝ)*profit D z) ≤ (listValNat es ms:ℝ) := by
  induction es generalizing S with
  | nil =>
    refine ⟨[],?_,?_⟩
    · simpa [listCapInt] using sum_nonneg (s := S) (fun z hz =>
        mul_nonneg (Nat.cast_nonneg (m z) : (0:ℝ) ≤ _) (hc z hz).1)
    · simp only [listValNat,Nat.cast_zero]
      apply sum_nonpos
      intro z hz
      have := (hc z hz).2
      simp at this
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) this
  | cons e es ih =>
    let A := S.filter (superior D e)
    let T := S.filter (fun z => ¬superior D e z)
    have ht : ∀ z ∈ T, 0 ≤ z.1 ∧ (profit D z ≤ 0 ∨ ∃ f ∈ es, superior D f z) := by
      intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      refine ⟨(hc z hz).1,?_⟩
      rcases (hc z hz).2 with h|⟨k,hk,hs⟩
      · exact Or.inl h
      · rcases List.mem_cons.mp hk with heq|hk
        · subst k; exact (he hs).elim
        · exact Or.inr ⟨k,hk,hs⟩
    obtain ⟨ms,hcap,hval⟩ := ih T ht
    let n := ∑ z ∈ A, m z
    have hs : (n:ℝ) * ((e.1:ℝ)/e.2.1) ≤ ∑ z ∈ A, (m z:ℝ)*z.1 := by
      unfold n; rw [Nat.cast_sum,Finset.sum_mul]
      exact sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (mem_filter.mp hz).2.1
        (Nat.cast_nonneg _))
    have hv : (∑ z ∈ A, (m z:ℝ)*profit D z) ≤ (n:ℝ)*e.2.2 := by
      unfold n; rw [Nat.cast_sum,Finset.sum_mul]
      exact sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (mem_filter.mp hz).2.2
        (Nat.cast_nonneg _))
    refine ⟨n::ms,?_,?_⟩
    · rw [← sum_filter_add_sum_filter_not S (superior D e)]
      exact add_le_add hs hcap
    · rw [← sum_filter_add_sum_filter_not S (superior D e)]
      simp only [listValNat,Nat.cast_add,Nat.cast_mul]
      exact add_le_add hv hval

def R : ℝ := (1569455043498:ℝ)/1000000000000
lemma margin (b : Bound) (n d e : ℕ) (hd : 0 < d) (h : b.ok n d e = true) :
    (b.density:ℝ)*(n/d) + e*scale + budget b n d e ≤ (scale:ℝ)*R := by
  simp only [Bound.ok,Bool.and_eq_true,Nat.ble_eq] at h
  have hh := h.1.1.1
  have hb : budget b n d e * d ≤ numerator * d - (b.density*n+e*scale*d) :=
    Nat.div_mul_le_self _ _
  have hv : b.density*n+e*scale*d + budget b n d e*d ≤ numerator*d := by omega
  have hc : (b.density:ℝ)*n + (e:ℝ)*scale*d + (budget b n d e:ℝ)*d ≤ (numerator:ℝ)*d :=
     by exact_mod_cast hv
  have he : (scale:ℝ)*R = (numerator:ℝ) := by norm_num [scale,R,numerator]
  rw [he,← mul_div_assoc,← le_sub_iff_add_le,← le_sub_iff_add_le,
        div_le_iff₀ (by exact_mod_cast hd)]
  linarith

theorem lift (b : Bound) (S : Finset Proxy) (ρ : ℝ) (n d e : ℕ) (hd : 0 < d)
    (h : b.ok n d e = true) (hc : Covers b S ρ) :
    Knap S ((n:ℝ)/d) ρ e R := by
  intro m hm
  obtain ⟨ms,hcap,hval⟩ := assign _ S _ hc.2 m
  have h1 : (listValNat b.options ms:ℝ) ≤ budget b n d e :=
    by exact_mod_cast bound_sound b n d e hd h ms (lt_of_le_of_lt hcap hm)
  have hs := hval.trans h1
  have hp := mul_le_mul_of_nonneg_left hm.le (sub_nonneg.mpr hc.1)
  have hi := margin b n d e hd h
  have he : (scale:ℝ)*(∑ z ∈ S, (m z:ℝ)*(z.2-ρ*z.1)) =
      (∑ z ∈ S, (m z:ℝ)*profit b.density z) +
      (b.density-ρ*scale)*(∑ z ∈ S, (m z:ℝ)*z.1) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz; unfold profit; ring
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < scale by norm_num [scale])
  rw [mul_add,he]
  linarith only [hp,hi,hs]

end
end C94.Temporal.Reduced
