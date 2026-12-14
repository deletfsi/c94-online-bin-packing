module
-- WU. Coupling the two large-class counters in a single invariant.
public import C94.Accounting

@[expose] public section

namespace C94
open Classical Finset
noncomputable section
set_option maxHeartbeats 1500000

def Linked (d : ℝ) (s : LC) : Prop :=
  d*s.n - s.P ≤ 1+d ∧
  (1+d)*(d*s.n - s.P) + (1-d)*((1+d)*s.n-s.N) ≤ 2*(1+d)

theorem linked_step {d : ℝ} {s s' : LC} (hd : 0 < d) (hu : d ≤ 1)
    (h : LCInv d s) (a : Linked d s) (k : LCStep d s s') : Linked d s' := by
  obtain ⟨ha,hb⟩ := a
  unfold Linked
  cases k with
  | idle => exact ⟨ha,hb⟩
  | complete hq =>
    simp only; push_cast
    exact ⟨ha,by linarith⟩
  | single hq hP =>
    have hN : (s.N : ℝ) = s.n + s.P := by
      have := h.bal; rw [hq] at this; exact_mod_cast (by omega)
    have he : d * s.n - s.P < 1 := by
      rw [hP]; have := Nat.lt_floor_add_one (d * s.n); linarith
    simp only; push_cast; rw [hN]
    constructor <;> linarith
  | newPair hq hP =>
    have hN : (s.N : ℝ) = s.n + s.P := by
      have := h.bal; rw [hq] at this; exact_mod_cast (by omega)
    simp only; push_cast; rw [hN]
    constructor <;> linarith
  | inplace hq hP =>
    simp only; push_cast; constructor <;> linarith
  | promote hP =>
    simp only; push_cast; constructor <;> linarith

theorem linked_run (τ : Table) (hτ : τ.WF) (I : List Item) (j : ℕ) :
    Linked (τ.d j) (lcOf ((v4 τ hτ).run I) j) := by
  induction I using List.reverseRecOn with
  | nil =>
    have := hτ.d_pos j
    change Linked (τ.d j) (lcOf State.init j)
    simp [Linked,lcOf,State.init,cenN,State.views]; linarith
  | append_singleton I x ih =>
    rw [OnlineAlg.run_append_single]
    have q := v4_ainv τ hτ I
    exact linked_step (hτ.d_pos j) (hτ.d_le j) (q.lc j) ih
      (lc_step ((v4 τ hτ).inv_run I) q.lc (stepD_dispatch hτ _ x) j)

theorem linked_deficit {d r₁ r₂ : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ ≤ 1) {s : LC}
    (h : LCInv d s) (hlink : Linked d s) :
    ((s.n : ℝ) - s.P) * r₁ + s.P * r₂ - ((1 - d) * r₁ + d * r₂) / (1 + d) * s.N ≤ 2 := by
  have hx : (1+d)*s.n - s.N ≤ 2*(1+d) := by linarith [h.items]
  have he : 0 ≤ d*s.n - s.P := sub_nonneg.mpr (h.consequences hd0 hd1).1
  have hp : 0 < 1+d := by linarith
  rw [div_mul_eq_mul_div,sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ hp]
  rcases le_total r₁ r₂ with hab | hab
  · have hr : 0 ≤ (1-d)*r₁ + d*r₂ := by
      have hf : 0 ≤ 1-d := by linarith
      positivity
    have hr' : (1-d)*r₁ + d*r₂ ≤ 1 := by nlinarith
    have hu := mul_le_mul_of_nonneg_right hx hr
    have hv := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hab)
      (mul_nonneg hp.le he)
    linarith only [hu,hv,mul_le_mul_of_nonneg_left hr' hp.le]
  · have hu := mul_le_mul_of_nonneg_right hlink.2 (sub_nonneg.mpr hab)
    have hv := mul_le_mul_of_nonneg_right hx hr₂0
    linarith only [hu,hv,mul_le_mul_of_nonneg_left hr₁1 hp.le]
end
end C94
