module
-- WU, v4.1. Adapted from C94.Branch and C94.Lift. The rows and prices are unchanged.
-- Contains code derived from Will Kirschenman, Copyright 2026, Apache-2.0.
public import C94.Lift

@[expose] public section

namespace C94.Temporal.Reduced
open Classical Finset
noncomputable section
set_option maxHeartbeats 1500000

def num41 : ℕ := 1569455043497823049

def budget41 (b : Bound) (n d offset : ℕ) :=
  (num41 * d - (b.density*n+offset*scale*d)) / d

def Bound.fine (b : Bound) (n d offset : ℕ) : Bool :=
  Nat.ble (b.density*n + offset*scale*d) (num41*d) &&
  b.options.all (fun e => Nat.ble 1 e.1 && Nat.ble 1 e.2.1) &&
  checkDescInt b.options &&
  bnbGoInt b.options n d (budget41 b n d offset)

def Parcel.fine (p : Parcel) := p.whole.fine 1 1 0 && p.gap.fine p.y.1 (p.y.2+1) 1
theorem fine_sound (b : Bound) (n d e : ℕ) (hd : 0 < d) (h : b.fine n d e = true) :
    ∀ ms, listCapInt b.options ms < (n : ℝ) / d → listValNat b.options ms ≤ budget41 b n d e := by
  simp only [Bound.fine,Bool.and_eq_true,List.all_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨_,hp⟩,hs⟩,hb⟩ := h
  exact bnbGoInt_sound _ _ _ _ hd (checkDescInt_pairwise _ hs rateIntLe_trans hp) hp hb
def rate41 : ℝ := (1569455043497823049:ℝ)/1000000000000000000
lemma margin41 (b : Bound) (n d e : ℕ) (hd : 0 < d) (h : b.fine n d e = true) :
    (b.density:ℝ)*(n/d) + e*scale + budget41 b n d e ≤ (scale:ℝ)*rate41 := by
  simp only [Bound.fine,Bool.and_eq_true,Nat.ble_eq] at h
  have hh := h.1.1.1
  have hb : budget41 b n d e * d ≤ num41 * d - (b.density*n+e*scale*d) :=
    Nat.div_mul_le_self _ _
  have hv : b.density*n+e*scale*d + budget41 b n d e*d ≤ num41*d := by omega
  have hc : (b.density:ℝ)*n + (e:ℝ)*scale*d + (budget41 b n d e:ℝ)*d ≤ (num41:ℝ)*d :=
     by exact_mod_cast hv
  have he : (scale:ℝ)*rate41 = (num41:ℝ) := by norm_num [scale,rate41,num41]
  rw [he,← mul_div_assoc,← le_sub_iff_add_le,← le_sub_iff_add_le,
        div_le_iff₀ (by exact_mod_cast hd)]
  linarith

theorem lift41 (b : Bound) (S : Finset Proxy) (ρ : ℝ) (n d e : ℕ) (hd : 0 < d)
    (h : b.fine n d e = true) (hc : Covers b S ρ) :
    Knap S ((n:ℝ)/d) ρ e rate41 := by
  intro m hm
  obtain ⟨ms,hcap,hval⟩ := assign _ S _ hc.2 m
  have h1 : (listValNat b.options ms:ℝ) ≤ budget41 b n d e :=
    by exact_mod_cast fine_sound b n d e hd h ms (lt_of_le_of_lt hcap hm)
  have hs := hval.trans h1
  have hp := mul_le_mul_of_nonneg_left hm.le (sub_nonneg.mpr hc.1)
  have hi := margin41 b n d e hd h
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
