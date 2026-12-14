module
-- Integer knapsack, extracted and adapted 2026-12-13 from PricingExec.lean
-- and PriceKnapsack.lean by Will Kirschenman, Apache-2.0.
public import C94.Target

@[expose] public section

namespace C94.Temporal.Reduced
open Classical Finset
set_option maxRecDepth 200000
def bnbLoop (step : Nat → Bool) : Nat → Bool
  | 0 => true
  | c + 1 => step (c + 1) && bnbLoop step c

def bnbGoInt (entries : List (Nat × Nat × Nat)) (rn rd bRem : Nat) : Bool :=
  match entries with
  | [] => true
  | (sn, sd, v) :: rest =>
    let rnSd := rn * sd
    let snRd := sn * rd
    match Nat.ble (rnSd * v) (bRem * snRd) with
    | true => true
    | false =>
      match Nat.ble rnSd snRd with
      | true => bnbGoInt rest rn rd bRem
      | false =>
        let rdSd := rd * sd
        let cmax := (rnSd - 1) / snRd
        match Nat.beq cmax 1 with
        | true =>
          Nat.ble v bRem &&
          bnbGoInt rest (rnSd - snRd) rdSd (bRem - v) &&
          bnbGoInt rest rn rd bRem
        | false =>
          bnbLoop (fun c =>
            let cv := c * v
            Nat.ble cv bRem && bnbGoInt rest (rnSd - c * snRd) rdSd (bRem - cv)) cmax &&
          bnbGoInt rest rn rd bRem

def rateIntLe (a b : Nat × Nat × Nat) : Bool :=
  Nat.ble (b.2.2 * b.2.1 * a.1) (a.2.2 * a.2.1 * b.1)

def checkDescInt : List (Nat × Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => rateIntLe a b && checkDescInt (b :: rest)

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


abbrev Entry := ℕ × ℕ × ℕ
def scale : ℕ := 1000000000000000000
def numerator : ℕ := 1569206000001000000
structure Bound where
  density : ℕ
  options : List Entry
structure Parcel where
  y : Num.F
  whole : Bound
  gap : Bound

def budget (b : Bound) (n d offset : ℕ) :=
  (numerator * d - (b.density*n+offset*scale*d)) / d

def Bound.ok (b : Bound) (n d offset : ℕ) : Bool :=
  Nat.ble (b.density*n + offset*scale*d) (numerator*d) &&
  b.options.all (fun e => Nat.ble 1 e.1 && Nat.ble 1 e.2.1) &&
  checkDescInt b.options &&
  bnbGoInt b.options n d (budget b n d offset)

def Parcel.ok (p : Parcel) := p.whole.ok 1 1 0 && p.gap.ok p.y.1 (p.y.2+1) 1
theorem bound_sound (b : Bound) (n d e : ℕ) (hd : 0 < d) (h : b.ok n d e = true) :
    ∀ ms, listCapInt b.options ms < (n : ℝ) / d → listValNat b.options ms ≤ budget b n d e := by
  simp only [Bound.ok,Bool.and_eq_true,List.all_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨_,hp⟩,hs⟩,hb⟩ := h
  exact bnbGoInt_sound _ _ _ _ hd (checkDescInt_pairwise _ hs rateIntLe_trans hp) hp hb
end C94.Temporal.Reduced
