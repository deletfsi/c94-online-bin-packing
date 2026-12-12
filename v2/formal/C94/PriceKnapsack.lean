-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertMaster
public import C94.PricingExec

/-!
# C94 — soundness proofs for the G2 pricing checker (`C94.PricingCert`)

Proves full mathematical soundness of the executable knapsack and blocked-sweep checker in
`C94.PricingExec` against `RowValid tbl t rp` and `weightOf (wt tbl t rp) B ≤ Rn / Rd`.
-/

@[expose] public section

namespace C94.Cert

set_option maxRecDepth 200000

/-! ## Section 1: Surplus-based Pricing Reduction -/

open Classical Finset

theorem pricing_core_surp {ι : Type*} [DecidableEq ι] (Ty : Finset ι)
    (ps sv : ι → ℝ) (prox : Item → Option ι) (D : ℝ) (wt : Item → ℝ)
    (htiny : ∀ x, prox x = none → wt x ≤ D * x.size)
    (hdisc : ∀ x j, prox x = some j → j ∈ Ty ∧ ps j < x.size ∧ wt x - D * x.size ≤ sv j)
    (B : List Item) :
    weightOf wt B ≤ D * load B + ∑ j ∈ Ty, (proxyCount prox B j : ℝ) * sv j ∧
    (∑ j ∈ Ty, (proxyCount prox B j : ℝ) * ps j) ≤ load B ∧
    ((∃ x ∈ B, (prox x).isSome) → (∑ j ∈ Ty, (proxyCount prox B j : ℝ) * ps j) < load B) := by
  induction B with
  | nil => simp [weightOf, proxyCount]
  | cons x B ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have hsplit : ∀ f : ι → ℝ, ∑ j ∈ Ty, (proxyCount prox (x :: B) j : ℝ) * f j =
        ∑ j ∈ Ty, (proxyCount prox B j : ℝ) * f j +
          ∑ j ∈ Ty, (if prox x = some j then f j else 0) := by
      intro f
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [proxyCount_cons]; split_ifs <;> push_cast <;> ring
    rw [hsplit, hsplit]
    simp only [weightOf, List.map_cons, List.sum_cons, load_cons] at ih1 ⊢
    have hxpos := x.pos
    cases hpx : prox x with
    | none =>
      simp only [reduceCtorEq, ite_false, Finset.sum_const_zero, add_zero]
      have := htiny x hpx
      refine ⟨by nlinarith, by linarith, ?_⟩
      rintro ⟨y, hy, hys⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [hpx] at hys; simp at hys
      · have := ih3 ⟨y, hy, hys⟩; linarith
    | some j₀ =>
      obtain ⟨hj₀, hps, hwt⟩ := hdisc x j₀ hpx
      have hsum : ∀ f : ι → ℝ, ∑ j ∈ Ty, (if some j₀ = some j then f j else 0) = f j₀ := by
        intro f
        simp only [Option.some.injEq]
        rw [Finset.sum_ite_eq Ty j₀ f, ite_eq_left hj₀]
      rw [hsum, hsum]
      refine ⟨?_, by linarith, fun _ => by linarith⟩
      linarith

theorem pricing_bound_surp {ι : Type*} [DecidableEq ι] (Ty : Finset ι)
    (ps sv : ι → ℝ) (prox : Item → Option ι) (D c K : ℝ) (wt : Item → ℝ) (hD : 0 ≤ D)
    (htiny : ∀ x, prox x = none → wt x ≤ D * x.size)
    (hdisc : ∀ x j, prox x = some j → j ∈ Ty ∧ ps j < x.size ∧ wt x - D * x.size ≤ sv j)
    (hknap : ∀ m : ι → ℕ, ((∀ j ∈ Ty, m j = 0) ∨ (∑ j ∈ Ty, (m j : ℝ) * ps j) < c) →
      ∑ j ∈ Ty, (m j : ℝ) * sv j ≤ K)
    (B : List Item) (hB : load B ≤ c) :
    weightOf wt B ≤ c * D + K := by
  obtain ⟨h1, -, h3⟩ := pricing_core_surp Ty ps sv prox D wt htiny hdisc B
  have hfeas : (∀ j ∈ Ty, proxyCount prox B j = 0) ∨
      (∑ j ∈ Ty, (proxyCount prox B j : ℝ) * ps j) < c := by
    by_cases hany : ∃ x ∈ B, (prox x).isSome
    · exact Or.inr (lt_of_lt_of_le (h3 hany) hB)
    · left
      intro j _
      unfold proxyCount
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx hpx
      exact hany ⟨x, hx, by simp at hpx; simp [hpx]⟩
  have hK := hknap (proxyCount prox B) hfeas
  have : D * load B ≤ D * c := mul_le_mul_of_nonneg_left hB hD
  linarith

theorem bin_weight_le_of_pricing_surp {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (wt : Item → ℝ) (t y D₁ D₂ R : ℝ) (_hty : t < y) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (Ty₁ : Finset ι₁) (ps₁ sv₁ : ι₁ → ℝ) (prox₁ : Item → Option ι₁) (K₁ : ℝ)
    (htiny₁ : ∀ x, x.size < 1 - t → prox₁ x = none → wt x ≤ D₁ * x.size)
    (hdisc₁ : ∀ x j, x.size < 1 - t → prox₁ x = some j →
      j ∈ Ty₁ ∧ ps₁ j < x.size ∧ wt x - D₁ * x.size ≤ sv₁ j)
    (hknap₁ : ∀ m : ι₁ → ℕ, ((∀ j ∈ Ty₁, m j = 0) ∨ (∑ j ∈ Ty₁, (m j : ℝ) * ps₁ j) < 1) →
      ∑ j ∈ Ty₁, (m j : ℝ) * sv₁ j ≤ K₁)
    (hR₁ : D₁ + K₁ ≤ R)
    (hbig : ∀ x, 1 - t ≤ x.size → wt x ≤ 1)
    (Ty₂ : Finset ι₂) (ps₂ sv₂ : ι₂ → ℝ) (prox₂ : Item → Option ι₂) (K₂ : ℝ)
    (htiny₂ : ∀ x, x.size ≤ t → prox₂ x = none → wt x ≤ D₂ * x.size)
    (hdisc₂ : ∀ x j, x.size ≤ t → prox₂ x = some j →
      j ∈ Ty₂ ∧ ps₂ j < x.size ∧ wt x - D₂ * x.size ≤ sv₂ j)
    (hknap₂ : ∀ m : ι₂ → ℕ, ((∀ j ∈ Ty₂, m j = 0) ∨ (∑ j ∈ Ty₂, (m j : ℝ) * ps₂ j) < y) →
      ∑ j ∈ Ty₂, (m j : ℝ) * sv₂ j ≤ K₂)
    (hR₂ : 1 + y * D₂ + K₂ ≤ R)
    (B : List Item) (hB : load B ≤ 1) : weightOf wt B ≤ R := by
  by_cases hx : ∃ x₀ ∈ B, 1 - t ≤ x₀.size
  · obtain ⟨x₀, hx₀, hbig₀⟩ := hx
    have hperm := List.perm_cons_erase hx₀
    have hrest : load (B.erase x₀) ≤ t := by
      have := load_perm hperm; rw [load_cons] at this; linarith
    have hsmall : ∀ x ∈ B.erase x₀, x.size ≤ t := by
      intro x hx'
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hx'
      have : x.size ≤ load (B.erase x₀) := by
        rw [hsplit]; simp only [load_append, load_cons]
        linarith [load_nonneg pre, load_nonneg post]
      linarith
    let prox₂' : Item → Option ι₂ := fun x => if x.size ≤ t then prox₂ x else none
    let wt' : Item → ℝ := fun x => if x.size ≤ t then wt x else D₂ * x.size
    have hrestw := pricing_bound_surp Ty₂ ps₂ sv₂ prox₂' D₂ y K₂ wt' hD₂
      (fun x hx' => by
        simp only [prox₂', wt'] at hx' ⊢
        split_ifs at hx' ⊢ with h
        · exact htiny₂ x h hx'
        · exact le_rfl)
      (fun x j hx' => by
        simp only [prox₂', wt'] at hx' ⊢
        split_ifs at hx' ⊢ with h
        have hd := hdisc₂ x j h hx'
        exact ⟨hd.1, hd.2.1, hd.2.2⟩)
      hknap₂ (B.erase x₀) (by linarith)
    have heq : weightOf wt' (B.erase x₀) = weightOf wt (B.erase x₀) := by
      unfold weightOf; congr 1
      apply List.map_congr_left
      intro x hx'; simp only [wt', ite_eq_left (hsmall x hx')]
    rw [weightOf_perm wt hperm]
    simp only [weightOf, List.map_cons, List.sum_cons]
    have := hbig x₀ hbig₀
    unfold weightOf at heq hrestw
    linarith
  · push Not at hx
    let prox₁' : Item → Option ι₁ := fun x => if x.size < 1 - t then prox₁ x else none
    let wt' : Item → ℝ := fun x => if x.size < 1 - t then wt x else D₁ * x.size
    have h := pricing_bound_surp Ty₁ ps₁ sv₁ prox₁' D₁ 1 K₁ wt' hD₁
      (fun x hx' => by
        simp only [prox₁', wt'] at hx' ⊢
        split_ifs at hx' ⊢ with h
        · exact htiny₁ x h hx'
        · exact le_rfl)
      (fun x j hx' => by
        simp only [prox₁', wt'] at hx' ⊢
        split_ifs at hx' ⊢ with h
        have hd := hdisc₁ x j h hx'
        exact ⟨hd.1, hd.2.1, hd.2.2⟩)
      hknap₁ B hB
    have heq : weightOf wt' B = weightOf wt B := by
      unfold weightOf; congr 1
      apply List.map_congr_left
      intro x hx'; simp only [wt', ite_eq_left (hx x hx')]
    unfold weightOf at heq h ⊢
    linarith

/-! ## Section 2: Sort, Knapsack & Split-Tail Soundness -/

lemma mergeAux_perm {α : Type} (le : α → α → Bool) (x : α) (xs : List α)
    (ms : List α → List α) (hms : ∀ ys, (ms ys).Perm (xs ++ ys)) :
    ∀ ys, (mergeAux le x xs ms ys).Perm (x :: xs ++ ys)
  | [] => by simp [mergeAux]
  | y :: ys => by
    unfold mergeAux
    cases h : le x y
    · exact ((mergeAux_perm le x xs ms hms ys).cons y).trans List.perm_middle.symm
    · exact (hms (y :: ys)).cons x

lemma mergeSorted_perm {α : Type} (le : α → α → Bool) :
    ∀ xs ys, (mergeSorted le xs ys).Perm (xs ++ ys)
  | [], ys => by simp [mergeSorted]
  | x :: xs, ys => mergeAux_perm le x xs (mergeSorted le xs) (mergeSorted_perm le xs) ys

lemma mergePairs_perm {α : Type} (le : α → α → Bool) :
    ∀ ls : List (List α), (mergePairs le ls).flatten.Perm ls.flatten
  | [] => by simp [mergePairs]
  | [a] => by simp [mergePairs]
  | a :: b :: rest => by
    simp only [mergePairs, List.flatten_cons]
    rw [← List.append_assoc]
    exact (mergeSorted_perm le a b).append (mergePairs_perm le rest)

lemma mergeAll_perm {α : Type} (le : α → α → Bool) :
    ∀ fuel (ls : List (List α)), (mergeAll le fuel ls).Perm ls.flatten
  | _, [] => by simp [mergeAll]
  | _, [a] => by simp [mergeAll]
  | 0, a :: b :: rest => by simp [mergeAll]
  | fuel + 1, a :: b :: rest =>
    (mergeAll_perm le fuel _).trans (mergePairs_perm le (a :: b :: rest))

lemma flatten_map_singleton {α : Type} : ∀ xs : List α, (xs.map (fun x => [x])).flatten = xs
  | [] => rfl
  | x :: xs => by simp [flatten_map_singleton xs]

theorem fastSort_perm {α : Type} (le : α → α → Bool) (fuel : Nat) (xs : List α) :
    (fastSort le fuel xs).Perm xs := by
  unfold fastSort
  simpa [flatten_map_singleton] using mergeAll_perm le fuel (xs.map (fun x => [x]))

theorem bnbLoop_spec (step : Nat → Bool) :
    ∀ n, bnbLoop step n = true → ∀ c, 1 ≤ c → c ≤ n → step c = true
  | 0, _, _, _, hc0 => by omega
  | n + 1, h, c, hc1, hcn => by
    simp only [bnbLoop, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le hcn with hlt | rfl
    · exact bnbLoop_spec step n h.2 c hc1 (by omega)
    · exact h.1

noncomputable def listCapInt (entries : List (Nat × Nat × Nat)) (ms : List Nat) : ℝ :=
  match entries, ms with
  | (sn, sd, _) :: es, m :: ms' => (m : ℝ) * ((sn : ℝ) / sd) + listCapInt es ms'
  | _, _ => 0

def listValNat (entries : List (Nat × Nat × Nat)) (ms : List Nat) : Nat :=
  match entries, ms with
  | (_, _, v) :: es, m :: ms' => m * v + listValNat es ms'
  | _, _ => 0

lemma listCapInt_nonneg : ∀ es ms, 0 ≤ listCapInt es ms
  | [], _ => by simp [listCapInt]
  | _ :: _, [] => by simp [listCapInt]
  | (_, _, _) :: es, _ :: ms' => by
    unfold listCapInt; have := listCapInt_nonneg es ms'; positivity

lemma listValNat_zero_of_all_zero : ∀ es ms, (∀ m ∈ ms, m = 0) → listValNat es ms = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | (_, _, _) :: es, m :: ms', hm => by
    have hm0 := hm m (by simp)
    subst hm0
    simp [listValNat, listValNat_zero_of_all_zero es ms' (fun m' hm' => hm m' (by simp [hm']))]

lemma listVal_lp_le (sn sd v : Nat) (hsn : 0 < sn) (hsd : 0 < sd) :
    ∀ es ms, (∀ e ∈ es, 0 < e.1 ∧ 0 < e.2.1 ∧ rateIntLe (sn, sd, v) e = true) →
    (listValNat es ms : ℝ) ≤ listCapInt es ms * ((v : ℝ) * sd / sn)
  | [], _ => by simp [listValNat, listCapInt]
  | _ :: _, [] => by simp [listValNat, listCapInt]
  | (s', d', v') :: es, m :: ms' => by
    intro h
    have he := h (s', d', v') (by simp)
    have ih := listVal_lp_le sn sd v hsn hsd es ms' (fun e he' => h e (by simp [he']))
    simp only [listValNat, listCapInt, Nat.cast_add, Nat.cast_mul, add_mul]
    have hr : rateIntLe (sn, sd, v) (s', d', v') = true := he.2.2
    unfold rateIntLe at hr
    simp only [Nat.ble_eq] at hr
    have h1 : (v' : ℝ) ≤ ((s' : ℝ) / d') * ((v : ℝ) * sd / sn) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast he.2.1)]
      have hcast : (v' : ℝ) * (d' : ℝ) * (sn : ℝ) ≤ (v : ℝ) * (sd : ℝ) * (s' : ℝ) := by exact_mod_cast hr
      nlinarith
    have h2 : (m : ℝ) * (v' : ℝ) ≤ (m : ℝ) * ((s' : ℝ) / d') * ((v : ℝ) * sd / sn) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
    linarith

lemma checkDescInt_pairwise : ∀ l : List (Nat × Nat × Nat),
    checkDescInt l = true →
    (∀ x y z, rateIntLe x y = true → rateIntLe y z = true → 0 < y.1 → 0 < y.2.1 →
      0 < x.1 → 0 < z.1 → rateIntLe x z = true) →
    (∀ e ∈ l, 0 < e.1 ∧ 0 < e.2.1) →
    l.Pairwise (fun a b => rateIntLe a b = true)
  | [], _, _, _ => List.Pairwise.nil
  | [x], _, _, _ => List.pairwise_singleton _ x
  | a :: b :: rest, h, htrans, hpos => by
    simp only [checkDescInt, Bool.and_eq_true] at h
    have ih := checkDescInt_pairwise (b :: rest) h.2 htrans (fun e he => hpos e (by simp [he]))
    refine List.pairwise_cons.2 ⟨?_, ih⟩
    have ih' := List.pairwise_cons.1 ih
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact h.1
    · have ha := hpos a (by simp)
      have hb := hpos b (by simp)
      have hcr := hpos c (by simp [hc'])
      exact htrans a b c h.1 (ih'.1 c hc') hb.1 hb.2 ha.1 hcr.1

lemma rateIntLe_trans (x y z : Nat × Nat × Nat)
    (hxy : rateIntLe x y = true) (hyz : rateIntLe y z = true)
    (hy1 : 0 < y.1) (hy2 : 0 < y.2.1) (_hx1 : 0 < x.1) (_hz1 : 0 < z.1) :
    rateIntLe x z = true := by
  unfold rateIntLe at hxy hyz ⊢
  simp only [Nat.ble_eq] at hxy hyz ⊢
  by_cases hy3 : y.2.2 = 0
  · simp only [hy3, Nat.zero_mul, Nat.le_zero, Nat.mul_eq_zero] at hyz
    rcases hyz with (h | h) | h
    · simp [h]
    · simp [h]
    · omega
  · have hy3p : 0 < y.2.2 := Nat.pos_of_ne_zero hy3
    have h1 : z.2.2 * z.2.1 * y.1 * (y.2.2 * y.2.1 * x.1) ≤
        y.2.2 * y.2.1 * z.1 * (y.2.2 * y.2.1 * x.1) := Nat.mul_le_mul_right _ hyz
    have h2 : y.2.2 * y.2.1 * z.1 * (y.2.2 * y.2.1 * x.1) ≤
        y.2.2 * y.2.1 * z.1 * (x.2.2 * x.2.1 * y.1) := Nat.mul_le_mul_left _ hxy
    have h3 : z.2.2 * z.2.1 * x.1 * (y.2.2 * y.2.1 * y.1) ≤
        x.2.2 * x.2.1 * z.1 * (y.2.2 * y.2.1 * y.1) := by
      calc
        z.2.2 * z.2.1 * x.1 * (y.2.2 * y.2.1 * y.1)
          = z.2.2 * z.2.1 * y.1 * (y.2.2 * y.2.1 * x.1) := by ring
        _ ≤ y.2.2 * y.2.1 * z.1 * (x.2.2 * x.2.1 * y.1) := le_trans h1 h2
        _ = x.2.2 * x.2.1 * z.1 * (y.2.2 * y.2.1 * y.1) := by ring
    exact Nat.le_of_mul_le_mul_right h3 (Nat.mul_pos (Nat.mul_pos hy3p hy2) hy1)

lemma allLpOK_mem (capN capD budInt : Nat) :
    ∀ es, allLpOK capN capD budInt es = true →
      ∀ e ∈ es, capN * e.2.2 * e.2.1 ≤ budInt * e.1 * capD
  | [], _, _, he => by simp at he
  | (sn, sd, v) :: es, hok, e, he => by
    simp only [allLpOK, Bool.and_eq_true, Nat.ble_eq] at hok
    rcases List.mem_cons.1 he with rfl | he'
    · exact hok.1
    · exact allLpOK_mem capN capD budInt es hok.2 e he'

lemma listValNat_allLp_le (capN capD budInt : Nat) (hcapN : 0 < capN) :
    ∀ es ms, (∀ e ∈ es, 0 < e.1 ∧ 0 < e.2.1 ∧ capN * e.2.2 * e.2.1 ≤ budInt * e.1 * capD) →
    (listValNat es ms : ℝ) ≤ listCapInt es ms * ((budInt : ℝ) * capD / capN)
  | [], _, _ => by simp [listValNat, listCapInt]
  | _ :: _, [], _ => by simp [listValNat, listCapInt]
  | (sn', sd', v') :: es', m' :: ms'', hrest => by
    have h1 := hrest (sn', sd', v') (by simp)
    have hih := listValNat_allLp_le capN capD budInt hcapN es' ms'' (fun e he' => hrest e (by simp [he']))
    simp only [listValNat, listCapInt, Nat.cast_add, Nat.cast_mul, add_mul]
    have hsd' : 0 < (sd' : ℝ) := by exact_mod_cast h1.2.1
    have hcN : 0 < (capN : ℝ) := by exact_mod_cast hcapN
    have hle : (v' : ℝ) ≤ ((sn' : ℝ) / sd') * ((budInt : ℝ) * capD / capN) := by
      field_simp
      have hcast : (capN : ℝ) * v' * sd' ≤ (budInt : ℝ) * sn' * capD := by exact_mod_cast h1.2.2
      linarith
    have hle2 : (m' : ℝ) * v' ≤ (m' : ℝ) * ((sn' : ℝ) / sd') * ((budInt : ℝ) * capD / capN) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg m')
    linarith

theorem allLpOK_sound (capN capD budInt : Nat) (hcapD : 0 < capD) :
    ∀ es ms, (∀ e ∈ es, 0 < e.1 ∧ 0 < e.2.1) →
    allLpOK capN capD budInt es = true →
    listCapInt es ms < (capN : ℝ) / capD →
    listValNat es ms ≤ budInt
  | [], _, _, _, _ => by simp [listValNat]
  | _ :: _, [], _, _, _ => by simp [listValNat]
  | (sn, sd, v) :: es, m :: ms', hpos, hok, hcap => by
    have hcapN : 0 < capN := by
      by_contra h0
      have hcz : capN = 0 := by omega
      subst hcz
      have := listCapInt_nonneg ((sn, sd, v) :: es) (m :: ms')
      simp at hcap; linarith
    have hmem := allLpOK_mem capN capD budInt ((sn, sd, v) :: es) hok
    have hsum := listValNat_allLp_le capN capD budInt hcapN ((sn, sd, v) :: es) (m :: ms')
      (fun e he => ⟨(hpos e he).1, (hpos e he).2, hmem e he⟩)
    have hrhs : listCapInt ((sn, sd, v) :: es) (m :: ms') * ((budInt : ℝ) * capD / capN) ≤ budInt := by
      have hm := mul_le_mul_of_nonneg_right hcap.le (by positivity : 0 ≤ (budInt : ℝ) * capD / capN)
      have heq : ((capN : ℝ) / capD) * ((budInt : ℝ) * capD / capN) = budInt := by
        have hcN : (capN : ℝ) ≠ 0 := by exact_mod_cast hcapN.ne'
        have hcD : (capD : ℝ) ≠ 0 := by exact_mod_cast hcapD.ne'
        field_simp
      linarith
    have hfin : (listValNat ((sn, sd, v) :: es) (m :: ms') : ℝ) ≤ budInt := le_trans hsum hrhs
    exact_mod_cast hfin

theorem bnbGoInt_sound : ∀ entries rn rd bRem,
    0 < rd →
    entries.Pairwise (fun a b => rateIntLe a b = true) →
    (∀ e ∈ entries, 0 < e.1 ∧ 0 < e.2.1) →
    bnbGoInt entries rn rd bRem = true →
    ∀ ms, listCapInt entries ms < (rn : ℝ) / rd →
    listValNat entries ms ≤ bRem
  | [], _, _, _, _, _, _, _, _ => by simp [listValNat]
  | (sn, sd, v) :: rest, rn, rd, bRem, hrd, hpair, hpos, hok, ms => by
    intro hcap
    cases ms with
    | nil => simp [listValNat]
    | cons m ms' =>
      have he := hpos (sn, sd, v) (by simp)
      have hpr := (List.pairwise_cons.1 hpair)
      have hrest_pos : ∀ e ∈ rest, 0 < e.1 ∧ 0 < e.2.1 := fun e he' => hpos e (by simp [he'])
      unfold bnbGoInt at hok
      dsimp only at hok
      have hm_lt_of : (m : ℝ) * ((sn : ℝ) / sd) < (rn : ℝ) / rd → m * (sn * rd) < rn * sd := by
        intro hlt
        have h' : (m : ℝ) * (sn : ℝ) * (rd : ℝ) < (rn : ℝ) * (sd : ℝ) := by
          rw [lt_div_iff₀ (by exact_mod_cast hrd)] at hlt
          rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ (by exact_mod_cast he.2)] at hlt
          exact hlt
        have h'' : ((m * (sn * rd) : ℕ) : ℝ) < ((rn * sd : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h''
      cases hlp : Nat.ble (rn * sd * v) (bRem * (sn * rd))
      · rw [hlp] at hok; dsimp only at hok
        cases hle : Nat.ble (rn * sd) (sn * rd)
        · rw [hle] at hok; dsimp only at hok
          have hm_lt : m * (sn * rd) < rn * sd := hm_lt_of (by
            unfold listCapInt at hcap; have := listCapInt_nonneg rest ms'; linarith)
          have hm_le : m ≤ (rn * sd - 1) / (sn * rd) := by
            rw [Nat.le_div_iff_mul_le (Nat.mul_pos he.1 hrd)]
            exact Nat.le_sub_one_of_lt hm_lt
          have hsub_cap : listCapInt rest ms' < ((rn * sd - m * (sn * rd) : ℕ) : ℝ) / ((rd * sd : ℕ) : ℝ) := by
            unfold listCapInt at hcap
            rw [Nat.cast_sub (by omega), lt_div_iff₀ (by exact_mod_cast Nat.mul_pos hrd he.2)]
            have hdiv : ((m : ℝ) * ((sn : ℝ) / sd) + listCapInt rest ms') * ((rd * sd : ℕ) : ℝ) <
                ((rn : ℝ) / rd) * ((rd * sd : ℕ) : ℝ) :=
              mul_lt_mul_of_pos_right hcap (by exact_mod_cast Nat.mul_pos hrd he.2)
            have hL : ((m : ℝ) * ((sn : ℝ) / sd) + listCapInt rest ms') * ((rd * sd : ℕ) : ℝ) =
                (m : ℝ) * (sn : ℝ) * (rd : ℝ) + listCapInt rest ms' * ((rd * sd : ℕ) : ℝ) := by
              have hsd0 : (sd : ℝ) ≠ 0 := by exact_mod_cast he.2.ne'
              push_cast; field_simp
            have hR : ((rn : ℝ) / rd) * ((rd * sd : ℕ) : ℝ) = (rn : ℝ) * (sd : ℝ) := by
              have hrd0 : (rd : ℝ) ≠ 0 := by exact_mod_cast hrd.ne'
              push_cast; field_simp
            rw [hL, hR] at hdiv
            push_cast at hdiv ⊢; linarith
          cases hc1 : Nat.beq ((rn * sd - 1) / (sn * rd)) 1
          · simp only [hc1, Bool.and_eq_true] at hok
            rcases Nat.eq_zero_or_pos m with rfl | hmpos
            · simp only [listValNat, Nat.zero_mul, Nat.zero_add]
              apply bnbGoInt_sound rest rn rd bRem hrd hpr.2 hrest_pos hok.2 ms'
              simpa [listCapInt] using hcap
            · have hstep := bnbLoop_spec _ _ hok.1 m hmpos hm_le
              simp only [Bool.and_eq_true, Nat.ble_eq] at hstep
              have ih := bnbGoInt_sound rest (rn * sd - m * (sn * rd)) (rd * sd) (bRem - m * v)
                (Nat.mul_pos hrd he.2) hpr.2 hrest_pos hstep.2 ms' hsub_cap
              simp only [listValNat]; omega
          · simp only [hc1, Bool.and_eq_true, Nat.ble_eq] at hok
            have hcm1 : (rn * sd - 1) / (sn * rd) = 1 := Nat.eq_of_beq_eq_true hc1
            rw [hcm1] at hm_le
            rcases Nat.eq_zero_or_pos m with rfl | hmpos
            · simp only [listValNat, Nat.zero_mul, Nat.zero_add]
              apply bnbGoInt_sound rest rn rd bRem hrd hpr.2 hrest_pos hok.2 ms'
              simpa [listCapInt] using hcap
            · have hm1 : m = 1 := by omega
              subst hm1
              have ih := bnbGoInt_sound rest (rn * sd - sn * rd) (rd * sd) (bRem - v)
                (Nat.mul_pos hrd he.2) hpr.2 hrest_pos hok.1.2 ms' (by simpa using hsub_cap)
              simp only [listValNat, Nat.one_mul]; omega
        · have hle' : rn * sd ≤ sn * rd := by simpa [Nat.ble_eq] using hle
          have hm0 : m = 0 := by
            by_contra hm
            have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
            have hnat := hm_lt_of (by unfold listCapInt at hcap; have := listCapInt_nonneg rest ms'; linarith)
            have hmul_le : 1 * (sn * rd) ≤ m * (sn * rd) := Nat.mul_le_mul_right _ hm1
            omega
          subst hm0
          rw [hle] at hok; dsimp only at hok
          simp only [listValNat, Nat.zero_mul, Nat.zero_add]
          apply bnbGoInt_sound rest rn rd bRem hrd hpr.2 hrest_pos hok ms'
          simpa [listCapInt] using hcap
      · have hlp' : rn * sd * v ≤ bRem * (sn * rd) := by simpa [Nat.ble_eq] using hlp
        have hle_lp := listVal_lp_le sn sd v he.1 he.2 ((sn, sd, v) :: rest) (m :: ms') (by
          intro e he'
          rcases List.mem_cons.1 he' with rfl | he''
          · refine ⟨he.1, he.2, ?_⟩; unfold rateIntLe; simp
          · exact ⟨(hrest_pos e he'').1, (hrest_pos e he'').2, hpr.1 e he''⟩)
        have hreal : (listValNat ((sn, sd, v) :: rest) (m :: ms') : ℝ) ≤ bRem := by
          have hv : 0 ≤ (v : ℝ) * sd / sn := by positivity
          have hmul : listCapInt ((sn, sd, v) :: rest) (m :: ms') * ((v : ℝ) * sd / sn) ≤
              ((rn : ℝ) / rd) * ((v : ℝ) * sd / sn) := mul_le_mul_of_nonneg_right hcap.le hv
          have hrhs : ((rn : ℝ) / rd) * ((v : ℝ) * sd / sn) ≤ bRem := by
            rw [div_mul_div_comm, div_le_iff₀ (by exact_mod_cast Nat.mul_pos hrd he.1)]
            have hcast : (rn : ℝ) * sd * v ≤ (bRem : ℝ) * (sn * rd) := by exact_mod_cast hlp'
            linarith
          linarith
        exact_mod_cast hreal

noncomputable def listCapEx (entries : List (Nat × Nat × Nat × Nat)) (ms : List Nat) : ℝ :=
  match entries, ms with
  | (sn, sd, _, _) :: es, m :: ms' => (m : ℝ) * ((sn : ℝ) / sd) + listCapEx es ms'
  | _, _ => 0

noncomputable def listValEx (entries : List (Nat × Nat × Nat × Nat)) (ms : List Nat) : ℝ :=
  match entries, ms with
  | (_, _, hn, hd) :: es, m :: ms' => (m : ℝ) * ((hn : ℝ) / hd) + listValEx es ms'
  | _, _ => 0

lemma listCapEx_nonneg : ∀ es ms, 0 ≤ listCapEx es ms
  | [], _ => by simp [listCapEx]
  | _ :: _, [] => by simp [listCapEx]
  | _ :: es, _ :: ms' => by unfold listCapEx; have := listCapEx_nonneg es ms'; positivity

lemma listValEx_lp_le (sn sd hn hd : Nat) (hsn : 0 < sn) (hsd : 0 < sd) (hhd : 0 < hd) :
    ∀ es ms, (∀ e ∈ es, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ rateExLe (sn, sd, hn, hd) e = true) →
    listValEx es ms ≤ listCapEx es ms * (((hn : ℝ) / hd) * sd / sn)
  | [], _ => by simp [listValEx, listCapEx]
  | _ :: _, [] => by simp [listValEx, listCapEx]
  | (s', d', hn', hd') :: es, m :: ms' => by
    intro h
    have he := h (s', d', hn', hd') (by simp)
    have ih := listValEx_lp_le sn sd hn hd hsn hsd hhd es ms' (fun e he' => h e (by simp [he']))
    simp only [listValEx, listCapEx, add_mul]
    have hr : rateExLe (sn, sd, hn, hd) (s', d', hn', hd') = true := he.2.2.2
    unfold rateExLe at hr
    simp only [Nat.ble_eq] at hr
    have h1 : (hn' : ℝ) / hd' ≤ ((s' : ℝ) / d') * (((hn : ℝ) / hd) * sd / sn) := by
      have hd'p : 0 < (d' : ℝ) := by exact_mod_cast he.2.1
      have hhd'p : 0 < (hd' : ℝ) := by exact_mod_cast he.2.2.1
      have hhd0 : 0 < (hd : ℝ) := by exact_mod_cast hhd
      have hsn0 : 0 < (sn : ℝ) := by exact_mod_cast hsn
      field_simp
      have hcast : (hn' : ℝ) * d' * hd * sn ≤ (hn : ℝ) * sd * hd' * s' := by exact_mod_cast hr
      nlinarith
    have h2 : (m : ℝ) * ((hn' : ℝ) / hd') ≤ (m : ℝ) * ((s' : ℝ) / d') * (((hn : ℝ) / hd) * sd / sn) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
    linarith

lemma rateExLe_trans (x y z : Nat × Nat × Nat × Nat)
    (hxy : rateExLe x y = true) (hyz : rateExLe y z = true)
    (hy1 : 0 < y.1) (_hy2 : 0 < y.2.1) (hy4 : 0 < y.2.2.2) :
    rateExLe x z = true := by
  unfold rateExLe at hxy hyz ⊢
  simp only [Nat.ble_eq] at hxy hyz ⊢
  have h1 : z.2.2.1 * z.2.1 * y.2.2.2 * y.1 * (y.2.2.1 * y.2.1 * x.2.2.2 * x.1) ≤
      y.2.2.1 * y.2.1 * z.2.2.2 * z.1 * (y.2.2.1 * y.2.1 * x.2.2.2 * x.1) :=
    Nat.mul_le_mul_right _ hyz
  have h2 : y.2.2.1 * y.2.1 * z.2.2.2 * z.1 * (y.2.2.1 * y.2.1 * x.2.2.2 * x.1) ≤
      y.2.2.1 * y.2.1 * z.2.2.2 * z.1 * (x.2.2.1 * x.2.1 * y.2.2.2 * y.1) :=
    Nat.mul_le_mul_left _ hxy
  have h3 : z.2.2.1 * z.2.1 * x.2.2.2 * x.1 * (y.2.2.1 * y.2.1 * y.2.2.2 * y.1) ≤
      x.2.2.1 * x.2.1 * z.2.2.2 * z.1 * (y.2.2.1 * y.2.1 * y.2.2.2 * y.1) := by
    calc
      z.2.2.1 * z.2.1 * x.2.2.2 * x.1 * (y.2.2.1 * y.2.1 * y.2.2.2 * y.1)
        = z.2.2.1 * z.2.1 * y.2.2.2 * y.1 * (y.2.2.1 * y.2.1 * x.2.2.2 * x.1) := by ring
      _ ≤ y.2.2.1 * y.2.1 * z.2.2.2 * z.1 * (x.2.2.1 * x.2.1 * y.2.2.2 * y.1) := le_trans h1 h2
      _ = x.2.2.1 * x.2.1 * z.2.2.2 * z.1 * (y.2.2.1 * y.2.1 * y.2.2.2 * y.1) := by ring
  by_cases hy3 : y.2.2.1 * y.2.1 = 0
  · rcases Nat.mul_eq_zero.1 hy3 with h0 | h0
    · simp only [h0, Nat.zero_mul, Nat.le_zero, Nat.mul_eq_zero] at hyz
      rcases hyz with ((h | h) | h) | h
      · simp [h]
      · simp [h]
      · omega
      · omega
    · omega
  · have hpos : 0 < y.2.2.1 * y.2.1 * y.2.2.2 * y.1 :=
      Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hy3) hy4) hy1
    exact Nat.le_of_mul_le_mul_right h3 hpos

lemma checkDescEx_pairwise : ∀ l : List (Nat × Nat × Nat × Nat),
    checkDescEx l = true →
    (∀ e ∈ l, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2) →
    l.Pairwise (fun a b => rateExLe a b = true)
  | [], _, _ => List.Pairwise.nil
  | [x], _, _ => List.pairwise_singleton _ x
  | a :: b :: rest, h, hpos => by
    simp only [checkDescEx, Bool.and_eq_true] at h
    have ih := checkDescEx_pairwise (b :: rest) h.2 (fun e he => hpos e (by simp [he]))
    refine List.pairwise_cons.2 ⟨?_, ih⟩
    have ih' := List.pairwise_cons.1 ih
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact h.1
    · have hb := hpos b (by simp)
      exact rateExLe_trans a b c h.1 (ih'.1 c hc') hb.1 hb.2.1 hb.2.2

theorem bnbGoExact_sound : ∀ entries rn rd bn bd,
    0 < rd → 0 < bd →
    entries.Pairwise (fun a b => rateExLe a b = true) →
    (∀ e ∈ entries, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2) →
    bnbGoExact entries rn rd bn bd = true →
    ∀ ms, listCapEx entries ms < (rn : ℝ) / rd →
    listValEx entries ms ≤ (bn : ℝ) / bd
  | [], _, _, bn, bd, _, _hbd, _, _, _, _ => by
    intro _; simp only [listValEx]; exact div_nonneg (Nat.cast_nonneg (α := ℝ) bn) (Nat.cast_nonneg (α := ℝ) bd)
  | (sn, sd, hn, hd) :: rest, rn, rd, bn, bd, hrd, hbd, hpair, hpos, hok, ms => by
    intro hcap
    cases ms with
    | nil => simp only [listValEx]; exact div_nonneg (Nat.cast_nonneg (α := ℝ) bn) (Nat.cast_nonneg (α := ℝ) bd)
    | cons m ms' =>
      have he := hpos (sn, sd, hn, hd) (by simp)
      have hpr := (List.pairwise_cons.1 hpair)
      have hrest_pos : ∀ e ∈ rest, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 := fun e he' => hpos e (by simp [he'])
      unfold bnbGoExact at hok; dsimp only at hok
      have hm_lt_of : (m : ℝ) * ((sn : ℝ) / sd) < (rn : ℝ) / rd → m * (sn * rd) < rn * sd := by
        intro hlt
        have h' : (m : ℝ) * (sn : ℝ) * (rd : ℝ) < (rn : ℝ) * (sd : ℝ) := by
          rw [lt_div_iff₀ (by exact_mod_cast hrd), mul_div_assoc', div_mul_eq_mul_div,
              div_lt_iff₀ (by exact_mod_cast he.2.1)] at hlt
          exact hlt
        have h'' : ((m * (sn * rd) : ℕ) : ℝ) < ((rn * sd : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h''
      cases hlp : Nat.ble (rn * hn * bd * sd) (bn * hd * sn * rd)
      · rw [hlp] at hok; dsimp only at hok
        cases hle : Nat.ble (rn * sd) (sn * rd)
        · rw [hle] at hok; dsimp only at hok
          have hm_lt : m * (sn * rd) < rn * sd := hm_lt_of (by
            unfold listCapEx at hcap; have := listCapEx_nonneg rest ms'; linarith)
          have hm_le : m ≤ (rn * sd - 1) / (rd * sn) := by
            rw [Nat.le_div_iff_mul_le (Nat.mul_pos hrd he.1)]
            nlinarith [Nat.le_sub_one_of_lt hm_lt]
          simp only [Bool.and_eq_true] at hok
          rcases Nat.eq_zero_or_pos m with rfl | hmpos
          · simp only [listValEx, Nat.cast_zero, zero_mul, zero_add]
            apply bnbGoExact_sound rest rn rd bn bd hrd hbd hpr.2 hrest_pos hok.2 ms'
            simpa [listCapEx] using hcap
          · have hstep := bnbLoop_spec _ _ hok.1 m hmpos hm_le
            simp only [Bool.and_eq_true, Nat.ble_eq] at hstep
            have hsub_cap : listCapEx rest ms' < ((rn * sd - m * sn * rd : ℕ) : ℝ) / ((rd * sd : ℕ) : ℝ) := by
              unfold listCapEx at hcap
              have hsub_nat : m * sn * rd ≤ rn * sd := by nlinarith
              rw [Nat.cast_sub hsub_nat, lt_div_iff₀ (by exact_mod_cast Nat.mul_pos hrd he.2.1)]
              have hdiv : ((m : ℝ) * ((sn : ℝ) / sd) + listCapEx rest ms') * ((rd * sd : ℕ) : ℝ) <
                  ((rn : ℝ) / rd) * ((rd * sd : ℕ) : ℝ) :=
                mul_lt_mul_of_pos_right hcap (by exact_mod_cast Nat.mul_pos hrd he.2.1)
              have hsd0 : (sd : ℝ) ≠ 0 := by exact_mod_cast he.2.1.ne'
              have hrd0 : (rd : ℝ) ≠ 0 := by exact_mod_cast hrd.ne'
              have hL : ((m : ℝ) * ((sn : ℝ) / sd) + listCapEx rest ms') * ((rd * sd : ℕ) : ℝ) =
                  (m : ℝ) * (sn : ℝ) * (rd : ℝ) + listCapEx rest ms' * ((rd * sd : ℕ) : ℝ) := by
                push_cast; field_simp
              have hR : ((rn : ℝ) / rd) * ((rd * sd : ℕ) : ℝ) = (rn : ℝ) * (sd : ℝ) := by
                push_cast; field_simp
              rw [hL, hR] at hdiv; push_cast at hdiv ⊢; linarith
            have ih := bnbGoExact_sound rest (rn * sd - m * sn * rd) (rd * sd) (bn * hd - m * hn * bd) (bd * hd)
              (Nat.mul_pos hrd he.2.1) (Nat.mul_pos hbd he.2.2) hpr.2 hrest_pos hstep.2 ms' hsub_cap
            simp only [listValEx]
            have hsub_val : m * hn * bd ≤ bn * hd := hstep.1
            have hbd0 : (bd : ℝ) ≠ 0 := by exact_mod_cast hbd.ne'
            have hhd0 : (hd : ℝ) ≠ 0 := by exact_mod_cast he.2.2.ne'
            rw [Nat.cast_sub hsub_val] at ih
            push_cast at ih ⊢
            have hsum_eq : (m : ℝ) * ((hn : ℝ) / hd) + ((bn : ℝ) * hd - m * hn * bd) / ((bd : ℝ) * hd) = bn / bd := by
              field_simp; ring
            linarith
        · have hle' : rn * sd ≤ sn * rd := by simpa [Nat.ble_eq] using hle
          have hm0 : m = 0 := by
            by_contra hm
            have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
            have hnat := hm_lt_of (by unfold listCapEx at hcap; have := listCapEx_nonneg rest ms'; linarith)
            have hmul_le : 1 * (sn * rd) ≤ m * (sn * rd) := Nat.mul_le_mul_right _ hm1
            omega
          subst hm0
          rw [hle] at hok; dsimp only at hok
          simp only [listValEx, Nat.cast_zero, zero_mul, zero_add]
          apply bnbGoExact_sound rest rn rd bn bd hrd hbd hpr.2 hrest_pos hok ms'
          simpa [listCapEx] using hcap
      · have hlp' : rn * hn * bd * sd ≤ bn * hd * sn * rd := by simpa [Nat.ble_eq] using hlp
        have hle_lp := listValEx_lp_le sn sd hn hd he.1 he.2.1 he.2.2 ((sn, sd, hn, hd) :: rest) (m :: ms') (by
          intro e he'
          rcases List.mem_cons.1 he' with rfl | he''
          · refine ⟨he.1, he.2.1, he.2.2, ?_⟩; unfold rateExLe; simp
          · exact ⟨(hrest_pos e he'').1, (hrest_pos e he'').2.1, (hrest_pos e he'').2.2, hpr.1 e he''⟩)
        have hv : 0 ≤ ((hn : ℝ) / hd) * sd / sn := by positivity
        have hmul : listCapEx ((sn, sd, hn, hd) :: rest) (m :: ms') * (((hn : ℝ) / hd) * sd / sn) ≤
            ((rn : ℝ) / rd) * (((hn : ℝ) / hd) * sd / sn) := mul_le_mul_of_nonneg_right hcap.le hv
        have hrhs : ((rn : ℝ) / rd) * (((hn : ℝ) / hd) * sd / sn) ≤ (bn : ℝ) / bd := by
          have hrd0 : 0 < (rd : ℝ) := by exact_mod_cast hrd
          have hhd0 : 0 < (hd : ℝ) := by exact_mod_cast he.2.2
          have hsn0 : 0 < (sn : ℝ) := by exact_mod_cast he.1
          have hbd0 : 0 < (bd : ℝ) := by exact_mod_cast hbd
          field_simp
          have hcast : (rn : ℝ) * hn * bd * sd ≤ (bn : ℝ) * hd * sn * rd := by exact_mod_cast hlp'
          nlinarith
        linarith

lemma listCapInt_nil_ms : ∀ es, listCapInt es [] = 0
  | [] => rfl
  | _ :: _ => rfl

lemma listValNat_nil_ms : ∀ es, listValNat es [] = 0
  | [] => rfl
  | _ :: _ => rfl

lemma listCapEx_nil_ms : ∀ es, listCapEx es [] = 0
  | [] => rfl
  | _ :: _ => rfl

lemma listValEx_nil_ms : ∀ es, listValEx es [] = 0
  | [] => rfl
  | _ :: _ => rfl

lemma perm_capValInt {es₁ es₂ : List (Nat × Nat × Nat)} (h : es₁.Perm es₂) :
    ∀ ms₂, ∃ ms₁, listCapInt es₁ ms₁ = listCapInt es₂ ms₂ ∧ listValNat es₁ ms₁ = listValNat es₂ ms₂ := by
  induction h with
  | nil => intro _; exact ⟨[], rfl, rfl⟩
  | cons x _ ih =>
    intro ms₂
    cases ms₂ with
    | nil => exact ⟨[], listCapInt_nil_ms _, listValNat_nil_ms _⟩
    | cons m ms' =>
      obtain ⟨ms₁, h1, h2⟩ := ih ms'
      exact ⟨m :: ms₁, by simp only [listCapInt, h1], by simp only [listValNat, h2]⟩
  | swap x y l =>
    intro ms₂
    cases ms₂ with
    | nil => exact ⟨[], listCapInt_nil_ms _, listValNat_nil_ms _⟩
    | cons m1 ms' =>
      cases ms' with
      | nil => exact ⟨[0, m1], by simp [listCapInt, listCapInt_nil_ms], by simp [listValNat, listValNat_nil_ms]⟩
      | cons m2 ms'' =>
        exact ⟨m2 :: m1 :: ms'', by simp only [listCapInt]; ring, by simp only [listValNat]; ring⟩
  | trans _ _ ih1 ih2 =>
    intro ms₃
    obtain ⟨ms₂, h2a, h2b⟩ := ih2 ms₃
    obtain ⟨ms₁, h1a, h1b⟩ := ih1 ms₂
    exact ⟨ms₁, h1a.trans h2a, h1b.trans h2b⟩

lemma perm_capValEx {es₁ es₂ : List (Nat × Nat × Nat × Nat)} (h : es₁.Perm es₂) :
    ∀ ms₂, ∃ ms₁, listCapEx es₁ ms₁ = listCapEx es₂ ms₂ ∧ listValEx es₁ ms₁ = listValEx es₂ ms₂ := by
  induction h with
  | nil => intro _; exact ⟨[], rfl, rfl⟩
  | cons x _ ih =>
    intro ms₂
    cases ms₂ with
    | nil => exact ⟨[], listCapEx_nil_ms _, listValEx_nil_ms _⟩
    | cons m ms' =>
      obtain ⟨ms₁, h1, h2⟩ := ih ms'
      exact ⟨m :: ms₁, by simp only [listCapEx, h1], by simp only [listValEx, h2]⟩
  | swap x y l =>
    intro ms₂
    cases ms₂ with
    | nil => exact ⟨[], listCapEx_nil_ms _, listValEx_nil_ms _⟩
    | cons m1 ms' =>
      cases ms' with
      | nil => exact ⟨[0, m1], by simp [listCapEx, listCapEx_nil_ms], by simp [listValEx, listValEx_nil_ms]⟩
      | cons m2 ms'' =>
        exact ⟨m2 :: m1 :: ms'', by simp only [listCapEx]; ring, by simp only [listValEx]; ring⟩
  | trans _ _ ih1 ih2 =>
    intro ms₃
    obtain ⟨ms₂, h2a, h2b⟩ := ih2 ms₃
    obtain ⟨ms₁, h1a, h1b⟩ := ih1 ms₂
    exact ⟨ms₁, h1a.trans h2a, h1b.trans h2b⟩

lemma splitFilter_capVal (p : Nat × Nat × Nat → Bool) : ∀ es ms,
    ∃ msH msT,
      listCapInt (es.filter p) msH + listCapInt (es.filter (fun e => !p e)) msT = listCapInt es ms ∧
      listValNat (es.filter p) msH + listValNat (es.filter (fun e => !p e)) msT = listValNat es ms
  | [], _ => ⟨[], [], by simp [listCapInt], by simp [listValNat]⟩
  | e :: es, [] =>
    ⟨[], [], by simp [listCapInt, listCapInt_nil_ms], by simp [listValNat, listValNat_nil_ms]⟩
  | e :: es, m :: ms => by
    obtain ⟨msH, msT, hc, hv⟩ := splitFilter_capVal p es ms
    cases hp : p e
    · refine ⟨msH, m :: msT, ?_, ?_⟩
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false, listCapInt]
        linarith
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false, listValNat]
        omega
    · refine ⟨m :: msH, msT, ?_, ?_⟩
      · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, listCapInt]
        linarith
      · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, listValNat]
        omega

def usedSum : List (Nat × Nat × Nat) → List Nat → Nat
  | _ :: es, m :: ms => m + usedSum es ms
  | _, _ => 0

lemma usedSum_eq_zero : ∀ es ms, usedSum es ms = 0 →
    listCapInt es ms = 0 ∧ listValNat es ms = 0
  | [], _, _ => ⟨by simp [listCapInt], by simp [listValNat]⟩
  | _ :: _, [], _ => ⟨by simp [listCapInt], by simp [listValNat]⟩
  | (_, _, _) :: es, m :: ms, h => by
    simp only [usedSum] at h
    have hm : m = 0 := by omega
    have hrest := usedSum_eq_zero es ms (by omega)
    subst hm
    simp [listCapInt, listValNat, hrest.1, hrest.2]

lemma usedSum_eq_one : ∀ es ms, usedSum es ms = 1 →
    ∃ e ∈ es, listCapInt es ms = (e.1 : ℝ) / e.2.1 ∧ listValNat es ms = e.2.2
  | [], _, h => by simp [usedSum] at h
  | _ :: _, [], h => by simp [usedSum] at h
  | e :: es, m :: ms, h => by
    simp only [usedSum] at h
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · obtain ⟨e', he', hc, hv⟩ := usedSum_eq_one es ms (by omega)
      exact ⟨e', by simp [he'], by simpa [listCapInt] using hc, by simpa [listValNat] using hv⟩
    · have hm1 : m = 1 := by omega
      have hrest := usedSum_eq_zero es ms (by omega)
      subst hm1
      exact ⟨e, by simp, by simp [listCapInt, hrest.1], by simp [listValNat, hrest.2]⟩

lemma usedSum_eq_two : ∀ es ms, usedSum es ms = 2 →
    ∃ pre e1 rest, es = pre ++ e1 :: rest ∧ ∃ e2 ∈ e1 :: rest,
      listCapInt es ms = (e1.1 : ℝ) / e1.2.1 + (e2.1 : ℝ) / e2.2.1 ∧
      listValNat es ms = e1.2.2 + e2.2.2
  | [], _, h => by simp [usedSum] at h
  | _ :: _, [], h => by simp [usedSum] at h
  | e :: es, m :: ms, h => by
    simp only [usedSum] at h
    rcases eq_or_ne m 0 with rfl | hm0
    · obtain ⟨pre, e1, rest, hsp, e2, he2, hc, hv⟩ := usedSum_eq_two es ms (by omega)
      refine ⟨e :: pre, e1, rest, by simp [hsp], e2, he2, ?_, ?_⟩
      · simp only [listCapInt, Nat.cast_zero, zero_mul, zero_add]; exact hc
      · simp only [listValNat, Nat.zero_mul, Nat.zero_add]; exact hv
    · rcases eq_or_ne m 1 with rfl | hm1
      · obtain ⟨e2, he2, hc, hv⟩ := usedSum_eq_one es ms (by omega)
        refine ⟨[], e, es, rfl, e2, by simp [he2], ?_, ?_⟩
        · simp only [listCapInt, Nat.cast_one, one_mul, hc]
        · simp only [listValNat, Nat.one_mul, hv]
      · have hm2 : m = 2 := by omega
        have hrest := usedSum_eq_zero es ms (by omega)
        subst hm2
        refine ⟨[], e, es, rfl, e, by simp, ?_, ?_⟩
        · simp only [listCapInt, Nat.cast_ofNat, hrest.1, add_zero]; ring
        · simp only [listValNat, hrest.2, add_zero, Nat.two_mul]

lemma head_cap_lb (capN capD : Nat) (hcapD : 0 < capD) : ∀ hs ms,
    (∀ e ∈ hs, 0 < e.1 ∧ 0 < e.2.1 ∧ isHeadEntry capN capD e = true) →
    (usedSum hs ms : ℝ) * ((capN : ℝ) / (3 * capD)) ≤ listCapInt hs ms
  | [], _, _ => by simp [usedSum, listCapInt]
  | _ :: _, [], _ => by simp [usedSum, listCapInt]
  | e :: hs, m :: ms, h => by
    have he := h e (by simp)
    have ih := head_cap_lb capN capD hcapD hs ms (fun e' he' => h e' (by simp [he']))
    have hhd : isHeadEntry capN capD e = true := he.2.2
    unfold isHeadEntry at hhd
    simp only [Nat.ble_eq] at hhd
    have hc : (capN : ℝ) / (3 * capD) ≤ (e.1 : ℝ) / e.2.1 := by
      rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast he.2.1)]
      have hcast : (e.2.1 : ℝ) * capN ≤ 3 * e.1 * capD := by exact_mod_cast hhd
      linarith
    have hm := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m)
    simp only [usedSum, listCapInt, Nat.cast_add, add_mul]
    linarith

lemma head_count_le_two (capN capD : Nat) (hcapD : 0 < capD) (hs ms)
    (h : ∀ e ∈ hs, 0 < e.1 ∧ 0 < e.2.1 ∧ isHeadEntry capN capD e = true)
    (hcap : listCapInt hs ms < (capN : ℝ) / capD) : usedSum hs ms ≤ 2 := by
  have hcapN : 0 < capN := by
    by_contra h0
    have hcz : capN = 0 := by omega
    subst hcz
    have := listCapInt_nonneg hs ms
    simp at hcap; linarith
  have hlb := head_cap_lb capN capD hcapD hs ms h
  have hunit : (0 : ℝ) < (capN : ℝ) / (3 * capD) := by positivity
  have hlt : (usedSum hs ms : ℝ) * ((capN : ℝ) / (3 * capD)) < 3 * ((capN : ℝ) / (3 * capD)) := by
    have heq : 3 * ((capN : ℝ) / (3 * capD)) = (capN : ℝ) / capD := by ring
    linarith
  have hlt' : (usedSum hs ms : ℝ) < 3 := lt_of_mul_lt_mul_right hlt hunit.le
  have hnat : usedSum hs ms < 3 := by exact_mod_cast hlt'
  omega

lemma filter_fit_capVal (hrn hrd : Nat) (hhrd : 0 < hrd) : ∀ l ms,
    (∀ e ∈ l, 0 < e.1 ∧ 0 < e.2.1) →
    listCapInt l ms < (hrn : ℝ) / hrd →
    ∃ ms',
      listCapInt (l.filter (fun e => Nat.blt (e.1 * hrd) (hrn * e.2.1))) ms' = listCapInt l ms ∧
      listValNat (l.filter (fun e => Nat.blt (e.1 * hrd) (hrn * e.2.1))) ms' = listValNat l ms
  | [], _, _, _ => ⟨[], by simp [listCapInt], by simp [listValNat]⟩
  | _ :: _, [], _, _ => ⟨[], by simp [listCapInt_nil_ms], by simp [listValNat_nil_ms]⟩
  | e :: l, m :: ms, hpos, hcap => by
    have he := hpos e (by simp)
    have hl : ∀ e' ∈ l, 0 < e'.1 ∧ 0 < e'.2.1 := fun e' he' => hpos e' (by simp [he'])
    cases hfit : Nat.blt (e.1 * hrd) (hrn * e.2.1)
    · have hge : hrn * e.2.1 ≤ e.1 * hrd := by
        have hnot : ¬ (e.1 * hrd + 1 ≤ hrn * e.2.1) := fun h => by
          have : Nat.blt (e.1 * hrd) (hrn * e.2.1) = true := Nat.ble_eq.mpr h
          rw [hfit] at this; cases this
        omega
      have hm0 : m = 0 := by
        by_contra hm
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
        have h1 : (hrn : ℝ) / hrd ≤ (e.1 : ℝ) / e.2.1 := by
          rw [div_le_div_iff₀ (by exact_mod_cast hhrd) (by exact_mod_cast he.2)]
          exact_mod_cast hge
        have h2 : (e.1 : ℝ) / e.2.1 ≤ (m : ℝ) * ((e.1 : ℝ) / e.2.1) := by
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
          have : 0 ≤ (e.1 : ℝ) / e.2.1 := by positivity
          nlinarith
        have h3 := listCapInt_nonneg l ms
        unfold listCapInt at hcap
        linarith
      subst hm0
      have hcap' : listCapInt l ms < (hrn : ℝ) / hrd := by simpa [listCapInt] using hcap
      obtain ⟨ms', hc, hv⟩ := filter_fit_capVal hrn hrd hhrd l ms hl hcap'
      exact ⟨ms', by simp [hfit, listCapInt, hc],
                   by simp [hfit, listValNat, hv]⟩
    · have hcap' : listCapInt l ms < (hrn : ℝ) / hrd := by
        have hnn : 0 ≤ (m : ℝ) * ((e.1 : ℝ) / e.2.1) := by positivity
        unfold listCapInt at hcap; linarith
      obtain ⟨ms', hc, hv⟩ := filter_fit_capVal hrn hrd hhrd l ms hl hcap'
      exact ⟨m :: ms', by simp [hfit, listCapInt, hc],
                        by simp [hfit, listValNat, hv]⟩

theorem remComboOK_sound (tail hints : List (Nat × Nat × Nat)) (rn rd bRem : Nat)
    (hrd : 0 < rd) (hpair : tail.Pairwise (fun a b => rateIntLe a b = true))
    (hpos : ∀ e ∈ tail, 0 < e.1 ∧ 0 < e.2.1)
    (hhints : ∀ h ∈ hints, 0 < h.2.1 ∧
      bnbGoInt (tail.filter (fun (sn, sd, _) => Nat.blt (sn * h.2.1) (h.1 * sd))) h.1 h.2.1 h.2.2 = true)
    (hok : remComboOK tail hints rn rd bRem = true) :
    ∀ msT, listCapInt tail msT < (rn : ℝ) / rd → listValNat tail msT ≤ bRem := by
  intro msT hcap
  cases tail with
  | nil => simp [listValNat]
  | cons t0 tailRest =>
    rcases t0 with ⟨t0n, t0d, t0v⟩
    simp only [remComboOK, Bool.or_eq_true, Nat.ble_eq, List.any_eq_true] at hok
    rcases hok with hlp | ⟨⟨hrn, hrd', hbud⟩, hmem, hle⟩
    · have he0 := hpos (t0n, t0d, t0v) (by simp)
      have hpr := (List.pairwise_cons.1 hpair).1
      have hle_lp := listVal_lp_le t0n t0d t0v he0.1 he0.2 ((t0n, t0d, t0v) :: tailRest) msT (by
        intro e he
        rcases List.mem_cons.1 he with rfl | he'
        · refine ⟨he0.1, he0.2, ?_⟩; unfold rateIntLe; simp
        · exact ⟨(hpos e (by simp [he'])).1, (hpos e (by simp [he'])).2, hpr e he'⟩)
      have hreal : (listValNat ((t0n, t0d, t0v) :: tailRest) msT : ℝ) ≤ bRem := by
        have hv : 0 ≤ (t0v : ℝ) * t0d / t0n := by positivity
        have hmul := mul_le_mul_of_nonneg_right hcap.le hv
        have hrhs : ((rn : ℝ) / rd) * ((t0v : ℝ) * t0d / t0n) ≤ bRem := by
          rw [div_mul_div_comm, div_le_iff₀ (by exact_mod_cast Nat.mul_pos hrd he0.1)]
          have hcast : (rn : ℝ) * t0v * t0d ≤ (bRem : ℝ) * t0n * rd := by exact_mod_cast hlp
          linarith
        linarith
      exact_mod_cast hreal
    · simp only [Bool.and_eq_true, Nat.ble_eq] at hle
      obtain ⟨hhrd', hbnb⟩ := hhints (hrn, hrd', hbud) hmem
      have hcap' : listCapInt ((t0n, t0d, t0v) :: tailRest) msT < (hrn : ℝ) / hrd' := by
        have hq : (rn : ℝ) / rd ≤ (hrn : ℝ) / hrd' := by
          rw [div_le_div_iff₀ (by exact_mod_cast hrd) (by exact_mod_cast hhrd')]
          exact_mod_cast hle.1
        linarith
      obtain ⟨ms', hc, hv⟩ := filter_fit_capVal hrn hrd' hhrd' ((t0n, t0d, t0v) :: tailRest) msT hpos hcap'
      rw [← hv]
      have hsub := bnbGoInt_sound (((t0n, t0d, t0v) :: tailRest).filter
          (fun e => Nat.blt (e.1 * hrd') (hrn * e.2.1))) hrn hrd' hbud hhrd'
        (hpair.filter _)
        (fun e he => hpos e (List.mem_of_mem_filter he))
        hbnb ms' (by rw [hc]; exact hcap')
      exact Nat.le_trans hsub hle.2

lemma splitPairsOK_sound (tail hints : List (Nat × Nat × Nat)) (capN capD bud s1n s1d v1 : Nat)
    (hcapD : 0 < capD) (hs1 : 0 < s1n ∧ 0 < s1d)
    (hpair : tail.Pairwise (fun a b => rateIntLe a b = true))
    (hpos : ∀ e ∈ tail, 0 < e.1 ∧ 0 < e.2.1)
    (hhints : ∀ h ∈ hints, 0 < h.2.1 ∧
      bnbGoInt (tail.filter (fun (sn, sd, _) => Nat.blt (sn * h.2.1) (h.1 * sd))) h.1 h.2.1 h.2.2 = true) :
    ∀ l₂, (∀ e ∈ l₂, 0 < e.1 ∧ 0 < e.2.1) →
    splitPairsOK tail hints capN capD bud s1n s1d v1 l₂ = true →
    ∀ e2 ∈ l₂, ∀ msT,
      (s1n : ℝ) / s1d + (e2.1 : ℝ) / e2.2.1 + listCapInt tail msT < (capN : ℝ) / capD →
      v1 + e2.2.2 + listValNat tail msT ≤ bud
  | [], _, _, _, he2, _, _ => by simp at he2
  | (s2n, s2d, v2) :: rest, hl₂, hok, e2, he2, msT, hcap => by
    simp only [splitPairsOK, Bool.and_eq_true] at hok
    rcases List.mem_cons.1 he2 with rfl | he2'
    · have hs2 := hl₂ (s2n, s2d, v2) (by simp)
      have hnn := listCapInt_nonneg tail msT
      have hfitR : (s1n : ℝ) / s1d + (s2n : ℝ) / s2d < (capN : ℝ) / capD := by linarith
      have hfitN : s1n * s2d * capD + s2n * s1d * capD < capN * s1d * s2d := by
        have hs1d0 : 0 < (s1d : ℝ) := by exact_mod_cast hs1.2
        have hs2d0 : 0 < (s2d : ℝ) := by exact_mod_cast hs2.2
        have hcD0 : 0 < (capD : ℝ) := by exact_mod_cast hcapD
        have : ((s1n * s2d * capD + s2n * s1d * capD : ℕ) : ℝ) < ((capN * s1d * s2d : ℕ) : ℝ) := by
          push_cast
          have := mul_lt_mul_of_pos_right hfitR (mul_pos (mul_pos hs1d0 hs2d0) hcD0)
          field_simp at this
          linarith
        exact_mod_cast this
      have hblt : Nat.blt (s1n * s2d * capD + s2n * s1d * capD) (capN * s1d * s2d) = true := by
        exact Nat.ble_eq.mpr (Nat.succ_le_of_lt hfitN)
      have hok1 := hok.1
      rw [hblt] at hok1
      simp only [Bool.and_eq_true, Nat.ble_eq] at hok1
      have hcapT : listCapInt tail msT <
          ((capN * s1d * s2d - (s1n * s2d + s2n * s1d) * capD : ℕ) : ℝ) / ((capD * s1d * s2d : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by nlinarith)]
        have hs1d0 : 0 < (s1d : ℝ) := by exact_mod_cast hs1.2
        have hs2d0 : 0 < (s2d : ℝ) := by exact_mod_cast hs2.2
        have hcD0 : 0 < (capD : ℝ) := by exact_mod_cast hcapD
        rw [lt_div_iff₀ (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hcapD hs1.2) hs2.2)]
        have hmul := mul_lt_mul_of_pos_right hcap (mul_pos (mul_pos hcD0 hs1d0) hs2d0)
        field_simp at hmul
        push_cast; linarith
      have htail := remComboOK_sound tail hints
        (capN * s1d * s2d - (s1n * s2d + s2n * s1d) * capD) (capD * s1d * s2d) (bud - (v1 + v2))
        (Nat.mul_pos (Nat.mul_pos hcapD hs1.2) hs2.2) hpair hpos hhints hok1.2 msT hcapT
      dsimp only at *; omega
    · exact splitPairsOK_sound tail hints capN capD bud s1n s1d v1 hcapD hs1 hpair hpos hhints
        rest (fun e he => hl₂ e (by simp [he])) hok.2 e2 he2' msT hcap

lemma splitCombosOK_sound1 (tail hints : List (Nat × Nat × Nat)) (capN capD bud : Nat)
    (hcapD : 0 < capD)
    (hpair : tail.Pairwise (fun a b => rateIntLe a b = true))
    (hpos : ∀ e ∈ tail, 0 < e.1 ∧ 0 < e.2.1)
    (hhints : ∀ h ∈ hints, 0 < h.2.1 ∧
      bnbGoInt (tail.filter (fun (sn, sd, _) => Nat.blt (sn * h.2.1) (h.1 * sd))) h.1 h.2.1 h.2.2 = true) :
    ∀ l₁, (∀ e ∈ l₁, 0 < e.1 ∧ 0 < e.2.1) →
    splitCombosOK tail hints capN capD bud l₁ = true →
    ∀ e1 ∈ l₁, ∀ msT,
      (e1.1 : ℝ) / e1.2.1 + listCapInt tail msT < (capN : ℝ) / capD →
      e1.2.2 + listValNat tail msT ≤ bud
  | [], _, _, _, he1, _, _ => by simp at he1
  | (s1n, s1d, v1) :: rest, hl₁, hok, e1, he1, msT, hcap => by
    simp only [splitCombosOK, Bool.and_eq_true] at hok
    rcases List.mem_cons.1 he1 with rfl | he1'
    · have hs1 := hl₁ (s1n, s1d, v1) (by simp)
      have hnn := listCapInt_nonneg tail msT
      have hfitR : (s1n : ℝ) / s1d < (capN : ℝ) / capD := by linarith
      have hfitN : s1n * capD < capN * s1d := by
        rw [div_lt_div_iff₀ (by exact_mod_cast hs1.2) (by exact_mod_cast hcapD)] at hfitR
        exact_mod_cast hfitR
      have hblt : Nat.blt (s1n * capD) (capN * s1d) = true := by exact Nat.ble_eq.mpr (Nat.succ_le_of_lt hfitN)
      have hok1 := hok.1
      rw [hblt] at hok1
      simp only [Bool.and_eq_true, Nat.ble_eq] at hok1
      have hcapT : listCapInt tail msT < ((capN * s1d - s1n * capD : ℕ) : ℝ) / ((capD * s1d : ℕ) : ℝ) := by
        rw [Nat.cast_sub (Nat.le_of_lt hfitN)]
        have hs1d0 : 0 < (s1d : ℝ) := by exact_mod_cast hs1.2
        have hcD0 : 0 < (capD : ℝ) := by exact_mod_cast hcapD
        rw [lt_div_iff₀ (by exact_mod_cast Nat.mul_pos hcapD hs1.2)]
        have hmul := mul_lt_mul_of_pos_right hcap (mul_pos hcD0 hs1d0)
        field_simp at hmul
        push_cast; linarith
      have htail := remComboOK_sound tail hints (capN * s1d - s1n * capD) (capD * s1d) (bud - v1)
        (Nat.mul_pos hcapD hs1.2) hpair hpos hhints hok1.1.2 msT hcapT
      dsimp only at *; omega
    · exact splitCombosOK_sound1 tail hints capN capD bud hcapD hpair hpos hhints
        rest (fun e he => hl₁ e (by simp [he])) hok.2 e1 he1' msT hcap

lemma splitCombosOK_sound2 (tail hints : List (Nat × Nat × Nat)) (capN capD bud : Nat)
    (hcapD : 0 < capD)
    (hpair : tail.Pairwise (fun a b => rateIntLe a b = true))
    (hpos : ∀ e ∈ tail, 0 < e.1 ∧ 0 < e.2.1)
    (hhints : ∀ h ∈ hints, 0 < h.2.1 ∧
      bnbGoInt (tail.filter (fun (sn, sd, _) => Nat.blt (sn * h.2.1) (h.1 * sd))) h.1 h.2.1 h.2.2 = true) :
    ∀ pre e1 rest, (∀ e ∈ pre ++ e1 :: rest, 0 < e.1 ∧ 0 < e.2.1) →
    splitCombosOK tail hints capN capD bud (pre ++ e1 :: rest) = true →
    ∀ e2 ∈ e1 :: rest, ∀ msT,
      (e1.1 : ℝ) / e1.2.1 + (e2.1 : ℝ) / e2.2.1 + listCapInt tail msT < (capN : ℝ) / capD →
      e1.2.2 + e2.2.2 + listValNat tail msT ≤ bud
  | [], (s1n, s1d, v1), rest, hl₁, hok, e2, he2, msT, hcap => by
    simp only [List.nil_append, splitCombosOK, Bool.and_eq_true] at hok hl₁
    have hs1 := hl₁ (s1n, s1d, v1) (by simp)
    have hnn := listCapInt_nonneg tail msT
    have hnn2 : 0 ≤ (e2.1 : ℝ) / e2.2.1 := by positivity
    have hfitR : (s1n : ℝ) / s1d < (capN : ℝ) / capD := by linarith
    have hfitN : s1n * capD < capN * s1d := by
      rw [div_lt_div_iff₀ (by exact_mod_cast hs1.2) (by exact_mod_cast hcapD)] at hfitR
      exact_mod_cast hfitR
    have hblt : Nat.blt (s1n * capD) (capN * s1d) = true := by exact Nat.ble_eq.mpr (Nat.succ_le_of_lt hfitN)
    have hok1 := hok.1
    rw [hblt] at hok1
    simp only [Bool.and_eq_true] at hok1
    exact splitPairsOK_sound tail hints capN capD bud s1n s1d v1 hcapD hs1 hpair hpos hhints
      ((s1n, s1d, v1) :: rest) hl₁ hok1.2 e2 he2 msT hcap
  | a :: pre, e1, rest, hl₁, hok, e2, he2, msT, hcap => by
    simp only [List.cons_append, splitCombosOK, Bool.and_eq_true] at hok
    exact splitCombosOK_sound2 tail hints capN capD bud hcapD hpair hpos hhints
      pre e1 rest (fun e he => hl₁ e (by simp [he])) hok.2 e2 he2 msT hcap

theorem splitTailCheck_sound (entries : List (Nat × Nat × Nat)) (capN capD bud : Nat)
    (hints : List (Nat × Nat × Nat)) (hcapD : 0 < capD)
    (hpair : entries.Pairwise (fun a b => rateIntLe a b = true))
    (hpos : ∀ e ∈ entries, 0 < e.1 ∧ 0 < e.2.1)
    (hok : splitTailCheck entries capN capD bud hints = true) :
    ∀ ms, listCapInt entries ms < (capN : ℝ) / capD → listValNat entries ms ≤ bud := by
  intro ms hcap
  unfold splitTailCheck at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨hhints, hrem0⟩, hcomb⟩ := hok
  set head := entries.filter (isHeadEntry capN capD)
  set tail := entries.filter (fun e => !(isHeadEntry capN capD e))
  have hhints' : ∀ h ∈ hints, 0 < h.2.1 ∧
      bnbGoInt (tail.filter (fun (sn, sd, _) => Nat.blt (sn * h.2.1) (h.1 * sd))) h.1 h.2.1 h.2.2 = true := by
    intro h hm
    have := hhints h hm
    simp only [Nat.blt_eq] at this
    exact ⟨this.1, this.2⟩
  obtain ⟨msH, msT, hcSum, hvSum⟩ := splitFilter_capVal (isHeadEntry capN capD) entries ms
  have htail_pair : tail.Pairwise (fun a b => rateIntLe a b = true) := hpair.filter _
  have htail_pos : ∀ e ∈ tail, 0 < e.1 ∧ 0 < e.2.1 := fun e he => hpos e (List.mem_of_mem_filter he)
  have hhead_pos : ∀ e ∈ head, 0 < e.1 ∧ 0 < e.2.1 ∧ isHeadEntry capN capD e = true := by
    intro e he
    have hm := List.mem_filter.1 he
    exact ⟨(hpos e hm.1).1, (hpos e hm.1).2, hm.2⟩
  have hcH : listCapInt head msH < (capN : ℝ) / capD := by
    have := listCapInt_nonneg tail msT; linarith
  have hle2 := head_count_le_two capN capD hcapD head msH hhead_pos hcH
  have hcSum' : listCapInt head msH + listCapInt tail msT = listCapInt entries ms := hcSum
  have hvSum' : listValNat head msH + listValNat tail msT = listValNat entries ms := hvSum
  have hm : usedSum head msH = 0 ∨ usedSum head msH = 1 ∨ usedSum head msH = 2 := by omega
  rcases hm with h0 | h1 | h2
  · obtain ⟨hch, hvh⟩ := usedSum_eq_zero head msH h0
    have hcapT : listCapInt tail msT < (capN : ℝ) / capD := by linarith
    have htail := remComboOK_sound tail hints capN capD bud hcapD htail_pair htail_pos hhints' hrem0 msT hcapT
    omega
  · obtain ⟨e1, he1, hch, hvh⟩ := usedSum_eq_one head msH h1
    have hcapT : (e1.1 : ℝ) / e1.2.1 + listCapInt tail msT < (capN : ℝ) / capD := by linarith
    have hres := splitCombosOK_sound1 tail hints capN capD bud hcapD htail_pair htail_pos hhints'
      head (fun e he => ⟨(hhead_pos e he).1, (hhead_pos e he).2.1⟩) hcomb e1 he1 msT hcapT
    omega
  · obtain ⟨pre, e1, rest, hsp, e2, he2, hch, hvh⟩ := usedSum_eq_two head msH h2
    have hcapT : (e1.1 : ℝ) / e1.2.1 + (e2.1 : ℝ) / e2.2.1 + listCapInt tail msT < (capN : ℝ) / capD := by
      linarith
    rw [hsp] at hcomb
    have hhl : ∀ e ∈ pre ++ e1 :: rest, 0 < e.1 ∧ 0 < e.2.1 := by
      intro e he; rw [← hsp] at he; exact ⟨(hhead_pos e he).1, (hhead_pos e he).2.1⟩
    have hres := splitCombosOK_sound2 tail hints capN capD bud hcapD htail_pair htail_pos hhints'
      pre e1 rest hhl hcomb e2 he2 msT hcapT
    omega

theorem solveIntList_sound (entsRaw : List (Nat × Nat × Nat)) (capN capD budInt : Nat)
    (splitHints? : Option (List (Nat × Nat × Nat))) (hcapD : 0 < capD)
    (hpos : ∀ e ∈ entsRaw, 0 < e.1 ∧ 0 < e.2.1)
    (hok : solveIntList entsRaw capN capD budInt splitHints? = true) :
    ∀ ms, listCapInt entsRaw ms < (capN : ℝ) / capD → listValNat entsRaw ms ≤ budInt := by
  intro ms hcap
  cases entsRaw with
  | nil => simp [listValNat]
  | cons a rest =>
    simp only [solveIntList] at hok
    cases hlp : allLpOK capN capD budInt (a :: rest)
    · rw [hlp] at hok
      dsimp only at hok
      simp only [Bool.and_eq_true] at hok
      set ents := fastSort rateIntLe 9 (a :: rest)
      have hperm : ents.Perm (a :: rest) := fastSort_perm rateIntLe 9 (a :: rest)
      have hpos' : ∀ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 := fun e he => hpos e (hperm.mem_iff.1 he)
      have hpair := checkDescInt_pairwise ents hok.1 rateIntLe_trans hpos'
      obtain ⟨ms', hc', hv'⟩ := perm_capValInt hperm ms
      rw [← hv']
      have hcap' : listCapInt ents ms' < (capN : ℝ) / capD := by linarith
      cases splitHints? with
      | none => exact bnbGoInt_sound ents capN capD budInt hcapD hpair hpos' hok.2 ms' hcap'
      | some hints => exact splitTailCheck_sound ents capN capD budInt hints hcapD hpair hpos' hok.2 ms' hcap'
    · exact allLpOK_sound capN capD budInt hcapD (a :: rest) ms hpos hlp hcap

theorem solveExactList_sound (kept : List (Nat × Nat × Nat × Nat)) (capN capD budN budD : Nat)
    (hcapD : 0 < capD) (hbudD : 0 < budD)
    (hpos : ∀ e ∈ kept, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2)
    (hok : solveExactList kept capN capD budN budD = true) :
    ∀ ms, listCapEx kept ms < (capN : ℝ) / capD → listValEx kept ms ≤ (budN : ℝ) / budD := by
  intro ms hcap
  cases kept with
  | nil => simp only [listValEx]; exact div_nonneg (Nat.cast_nonneg (α := ℝ) budN) (Nat.cast_nonneg (α := ℝ) budD)
  | cons a rest =>
    simp only [solveExactList, Bool.and_eq_true] at hok
    set sorted := fastSort rateExLe 9 (a :: rest)
    have hperm : sorted.Perm (a :: rest) := fastSort_perm rateExLe 9 (a :: rest)
    have hpos' : ∀ e ∈ sorted, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 :=
      fun e he => hpos e (hperm.mem_iff.1 he)
    have hpair := checkDescEx_pairwise sorted hok.1 hpos'
    obtain ⟨ms', hc', hv'⟩ := perm_capValEx hperm ms
    rw [← hv']
    exact bnbGoExact_sound sorted capN capD budN budD hcapD hbudD hpair hpos' hok.2 ms' (by linarith)

end C94.Cert
