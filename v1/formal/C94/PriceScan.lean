-- Modified for the 3,000-row C94 v1 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn
public import C94.PriceSweep

@[expose] public section
namespace C94.Cert
set_option maxRecDepth 200000
set_option Elab.async false
open Classical Finset
attribute [local irreducible] propL bL resL canonEvs

/-! ## Section 4: Scan, Row & Chunk Soundness -/

lemma listCapInt_ofFn (ents : List (Nat × Nat × Nat)) (m : Fin ents.length → Nat) :
    listCapInt ents (List.ofFn m) = ∑ i : Fin ents.length, (m i : ℝ) * ((ents[i].1 : ℝ) / ents[i].2.1) := by
  induction ents with
  | nil => simp [listCapInt]
  | cons a rest ih =>
    rw [List.ofFn_succ, listCapInt]
    change _ = ∑ i : Fin (rest.length + 1), _
    rw [Fin.sum_univ_succ]
    simp [ih]

lemma listValNat_ofFn (ents : List (Nat × Nat × Nat)) (m : Fin ents.length → Nat) :
    (listValNat ents (List.ofFn m) : ℝ) = ∑ i : Fin ents.length, (m i : ℝ) * (ents[i].2.2 : ℝ) := by
  induction ents with
  | nil => simp [listValNat]
  | cons a rest ih =>
    rw [List.ofFn_succ, listValNat]
    change _ = ∑ i : Fin (rest.length + 1), _
    rw [Fin.sum_univ_succ]
    push_cast
    simp [ih]

lemma listCapEx_ofFn (ents : List (Nat × Nat × Nat × Nat)) (m : Fin ents.length → Nat) :
    listCapEx ents (List.ofFn m) = ∑ i : Fin ents.length, (m i : ℝ) * ((ents[i].1 : ℝ) / ents[i].2.1) := by
  induction ents with
  | nil => simp [listCapEx]
  | cons a rest ih =>
    rw [List.ofFn_succ, listCapEx]
    change _ = ∑ i : Fin (rest.length + 1), _
    rw [Fin.sum_univ_succ]
    simp [ih]

lemma listValEx_ofFn (ents : List (Nat × Nat × Nat × Nat)) (m : Fin ents.length → Nat) :
    listValEx ents (List.ofFn m) = ∑ i : Fin ents.length, (m i : ℝ) * ((ents[i].2.2.1 : ℝ) / ents[i].2.2.2) := by
  induction ents with
  | nil => simp [listValEx]
  | cons a rest ih =>
    rw [List.ofFn_succ, listValEx]
    change _ = ∑ i : Fin (rest.length + 1), _
    rw [Fin.sum_univ_succ]
    simp [ih]

def DomInt (lastS : ℝ) (bestV : Nat) (acc : List (Nat × Nat × Nat)) : Prop :=
  (∀ e ∈ acc, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 ≤ lastS) ∧
  (0 < bestV → ∃ e ∈ acc, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 ≤ lastS ∧ e.2.2 = bestV)

lemma domInt_nil : DomInt 0 0 [] :=
  ⟨fun _ h => by simp at h, fun h => by omega⟩

lemma domInt_mono {lastS lastS' : ℝ} {bestV : Nat} {acc : List (Nat × Nat × Nat)}
    (h : DomInt lastS bestV acc) (hle : lastS ≤ lastS') : DomInt lastS' bestV acc :=
  ⟨fun e he => let ⟨a, b, c⟩ := h.1 e he; ⟨a, b, le_trans c hle⟩,
   fun hb => let ⟨e, he, a, b, c, d⟩ := h.2 hb; ⟨e, he, a, b, le_trans c hle, d⟩⟩

lemma pushInt1_sub (Dint sn sd pNum pDen bestV : Nat) (acc : List (Nat × Nat × Nat)) :
    ∀ e ∈ acc, e ∈ (pushInt1 Dint sn sd pNum pDen bestV acc).2 := by
  intro e he
  unfold pushInt1
  cases Nat.ble (pNum * sd) (pDen * (bestV * sd + Dint * sn)) <;> simp [he]

lemma pushIntCap_sub (capN capD Dint sn sd pNum pDen bestV : Nat) (acc : List (Nat × Nat × Nat)) :
    ∀ e ∈ acc, e ∈ (pushIntCap capN capD Dint sn sd pNum pDen bestV acc).2 := by
  intro e he
  unfold pushIntCap
  cases Nat.blt (sn * capD) (capN * sd)
  · exact he
  · exact pushInt1_sub Dint sn sd pNum pDen bestV acc e he

lemma pushInt1_spec (Dint sn sd pNum pDen bestV : Nat) (acc : List (Nat × Nat × Nat))
    (hsn : 0 < sn) (hsd : 0 < sd) (hpDen : 0 < pDen)
    {lastS : ℝ} (hlast : lastS ≤ (sn : ℝ) / sd) (hdom : DomInt lastS bestV acc) :
    let res := pushInt1 Dint sn sd pNum pDen bestV acc
    DomInt ((sn : ℝ) / sd) res.1 res.2 ∧
    ∀ (x_size w_x : ℝ), (sn : ℝ) / sd < x_size → w_x ≤ (pNum : ℝ) / ((pDen : ℝ) * SV) →
      w_x ≤ ((Dint : ℝ) / SV) * x_size ∨
      ∃ e ∈ res.2, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 < x_size ∧
        w_x - ((Dint : ℝ) / SV) * x_size ≤ (e.2.2 : ℝ) / SV := by
  dsimp only
  unfold pushInt1
  have hsdR : (0 : ℝ) < sd := by exact_mod_cast hsd
  have hpDenR : (0 : ℝ) < pDen := by exact_mod_cast hpDen
  have hSVR : (0 : ℝ) < SV := by exact_mod_cast SV_pos
  have hDint_nn : (0 : ℝ) ≤ (Dint : ℝ) / SV := by positivity
  cases hble : Nat.ble (pNum * sd) (pDen * (bestV * sd + Dint * sn))
  · dsimp only
    have hgt : pDen * (bestV * sd + Dint * sn) < pNum * sd := by
      have hn : ¬ (pNum * sd ≤ pDen * (bestV * sd + Dint * sn)) := fun h => by
        rw [Nat.ble_eq.mpr h] at hble; cases hble
      omega
    have hmd_pos : 0 < pDen * sd := Nat.mul_pos hpDen hsd
    have hge : pDen * Dint * sn ≤ pNum * sd := by
      have : pDen * Dint * sn = pDen * (Dint * sn) := by ring
      have : pDen * (Dint * sn) ≤ pDen * (bestV * sd + Dint * sn) :=
        Nat.mul_le_mul_left pDen (Nat.le_add_left _ _)
      omega
    set vNew := (pNum * sd - pDen * Dint * sn + (pDen * sd) - 1) / (pDen * sd)
    have hceil := le_ceilDiv_mul (pNum * sd - pDen * Dint * sn) (pDen * sd) hmd_pos
    change pNum * sd - pDen * Dint * sn ≤ vNew * (pDen * sd) at hceil
    have hnat : pNum * sd ≤ vNew * (pDen * sd) + pDen * Dint * sn := by omega
    have hreal : (pNum : ℝ) * sd ≤ (vNew : ℝ) * (pDen * sd) + pDen * Dint * sn := by
      exact_mod_cast hnat
    have hdom' : DomInt ((sn : ℝ) / sd) vNew ((sn, sd, vNew) :: acc) := by
      refine ⟨fun e he => ?_, fun _ => ⟨(sn, sd, vNew), by simp, hsn, hsd, le_rfl, rfl⟩⟩
      rcases List.mem_cons.1 he with rfl | he'
      · exact ⟨hsn, hsd, le_rfl⟩
      · have h0 := hdom.1 e he'
        exact ⟨h0.1, h0.2.1, le_trans h0.2.2 hlast⟩
    refine ⟨hdom', fun x_size w_x hx_gt hwx => Or.inr ⟨(sn, sd, vNew), by simp, hsn, hsd, hx_gt, ?_⟩⟩
    have h1 : (pNum : ℝ) / ((pDen : ℝ) * SV) ≤ (vNew : ℝ) / SV + ((Dint : ℝ) / SV) * ((sn : ℝ) / sd) := by
      rw [div_le_iff₀ (mul_pos hpDenR hSVR)]
      have h2 : ((vNew : ℝ) / SV + ((Dint : ℝ) / SV) * ((sn : ℝ) / sd)) * ((pDen : ℝ) * SV) =
          ((vNew : ℝ) * (pDen * sd) + pDen * Dint * sn) / sd := by
        field_simp
      rw [h2, le_div_iff₀ hsdR]
      exact hreal
    have h3 : ((Dint : ℝ) / SV) * ((sn : ℝ) / sd) ≤ ((Dint : ℝ) / SV) * x_size :=
      mul_le_mul_of_nonneg_left hx_gt.le hDint_nn
    linarith
  · dsimp only
    refine ⟨domInt_mono hdom hlast, fun x_size w_x hx_gt hwx => ?_⟩
    have hleN : pNum * sd ≤ pDen * (bestV * sd + Dint * sn) := Nat.ble_eq.mp hble
    have hleR : (pNum : ℝ) * sd ≤ (pDen : ℝ) * ((bestV : ℝ) * sd + (Dint : ℝ) * sn) := by
      exact_mod_cast hleN
    have hbound : (pNum : ℝ) / ((pDen : ℝ) * SV) ≤ (bestV : ℝ) / SV + ((Dint : ℝ) / SV) * ((sn : ℝ) / sd) := by
      rw [div_le_iff₀ (mul_pos hpDenR hSVR)]
      have h2 : ((bestV : ℝ) / SV + ((Dint : ℝ) / SV) * ((sn : ℝ) / sd)) * ((pDen : ℝ) * SV) =
          ((pDen : ℝ) * ((bestV : ℝ) * sd + (Dint : ℝ) * sn)) / sd := by
        field_simp
      rw [h2, le_div_iff₀ hsdR]
      exact hleR
    have h3 : ((Dint : ℝ) / SV) * ((sn : ℝ) / sd) ≤ ((Dint : ℝ) / SV) * x_size :=
      mul_le_mul_of_nonneg_left hx_gt.le hDint_nn
    rcases Nat.eq_zero_or_pos bestV with hb0 | hbpos
    · left; rw [hb0, Nat.cast_zero, zero_div, zero_add] at hbound; linarith
    · right
      obtain ⟨e, he, ha, hb, hc, hd⟩ := hdom.2 hbpos
      refine ⟨e, he, ha, hb, lt_of_le_of_lt (le_trans hc hlast) hx_gt, ?_⟩
      rw [hd]; linarith

lemma pushIntCap_spec (capN capD Dint sn sd pNum pDen bestV : Nat) (acc : List (Nat × Nat × Nat))
    (hcapD : 0 < capD) (hsn : 0 < sn) (hsd : 0 < sd) (hpDen : 0 < pDen)
    {lastS : ℝ} (hlast : lastS ≤ (sn : ℝ) / sd) (hdom : DomInt lastS bestV acc) :
    let res := pushIntCap capN capD Dint sn sd pNum pDen bestV acc
    ∀ (x_size w_x : ℝ), (sn : ℝ) / sd < x_size → x_size ≤ (capN : ℝ) / capD →
      w_x ≤ (pNum : ℝ) / ((pDen : ℝ) * SV) →
      w_x ≤ ((Dint : ℝ) / SV) * x_size ∨
      ∃ e ∈ res.2, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 < x_size ∧
        w_x - ((Dint : ℝ) / SV) * x_size ≤ (e.2.2 : ℝ) / SV := by
  dsimp only
  unfold pushIntCap
  intro x_size w_x hx_gt hx_cap hwx
  have hsdR : (0 : ℝ) < sd := by exact_mod_cast hsd
  have hcapDR : (0 : ℝ) < capD := by exact_mod_cast hcapD
  have hlt : sn * capD < capN * sd := by
    have hreal : (sn : ℝ) / sd < (capN : ℝ) / capD := lt_of_lt_of_le hx_gt hx_cap
    rw [div_lt_div_iff₀ hsdR hcapDR] at hreal
    exact_mod_cast hreal
  have hbl : Nat.blt (sn * capD) (capN * sd) = true := Nat.ble_eq.mpr hlt
  rw [hbl]; dsimp only
  exact (pushInt1_spec Dint sn sd pNum pDen bestV acc hsn hsd hpDen hlast hdom).2 x_size w_x hx_gt hwx

def DomEx (lastS : ℝ) (bestN bestD : Nat) (acc : List (Nat × Nat × Nat × Nat)) : Prop :=
  0 < bestD ∧
  (∀ e ∈ acc, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 ≤ lastS) ∧
  (0 < bestN → ∃ e ∈ acc, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 ≤ lastS ∧
    (e.2.2.1 : ℝ) / e.2.2.2 = (bestN : ℝ) / bestD)

lemma domEx_init : DomEx 0 0 1 [] :=
  ⟨by decide, fun _ h => by simp at h, fun h => by omega⟩

lemma domEx_mono {lastS lastS' : ℝ} {bestN bestD : Nat} {acc : List (Nat × Nat × Nat × Nat)}
    (h : DomEx lastS bestN bestD acc) (hle : lastS ≤ lastS') : DomEx lastS' bestN bestD acc :=
  ⟨h.1,
   fun e he => let ⟨a, b, c, d⟩ := h.2.1 e he; ⟨a, b, c, le_trans d hle⟩,
   fun hb => let ⟨e, he, a, b, c, d, eqv⟩ := h.2.2 hb; ⟨e, he, a, b, c, le_trans d hle, eqv⟩⟩

lemma pushSurpEx_sub (capN capD Dn Dd sn sd hn hd : Nat)
    (accSt : Nat × Nat × List (Nat × Nat × Nat × Nat)) :
    ∀ e ∈ accSt.2.2, e ∈ (pushSurpEx capN capD Dn Dd sn sd hn hd accSt).2.2 := by
  intro e he
  rcases accSt with ⟨bN, bD, acc⟩
  unfold pushSurpEx
  dsimp only
  cases Nat.blt (sn * capD) (capN * sd) && Nat.blt (sn * hd * Dn) (hn * sd * Dd)
  · exact he
  · dsimp only
    cases Nat.blt (bN * (hd * sd * Dd)) ((hn * sd * Dd - sn * hd * Dn) * bD) <;> simp [he]

lemma pushSurpEx_spec (capN capD Dn Dd sn sd hn hd : Nat)
    (bestN bestD : Nat) (acc : List (Nat × Nat × Nat × Nat))
    (hcapD : 0 < capD) (hDd : 0 < Dd) (hsn : 0 < sn) (hsd : 0 < sd) (hhd : 0 < hd)
    {lastS : ℝ} (hlast : lastS ≤ (sn : ℝ) / sd) (hdom : DomEx lastS bestN bestD acc) :
    let res := pushSurpEx capN capD Dn Dd sn sd hn hd (bestN, bestD, acc)
    DomEx ((sn : ℝ) / sd) res.1 res.2.1 res.2.2 ∧
    ∀ (x_size w_x : ℝ), (sn : ℝ) / sd < x_size → x_size ≤ (capN : ℝ) / capD →
      w_x ≤ (hn : ℝ) / hd →
      w_x ≤ ((Dn : ℝ) / Dd) * x_size ∨
      ∃ e ∈ res.2.2, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 < x_size ∧
        w_x - ((Dn : ℝ) / Dd) * x_size ≤ (e.2.2.1 : ℝ) / e.2.2.2 := by
  dsimp only
  unfold pushSurpEx
  dsimp only
  have hsdR : (0 : ℝ) < sd := by exact_mod_cast hsd
  have hDdR : (0 : ℝ) < Dd := by exact_mod_cast hDd
  have hhdR : (0 : ℝ) < hd := by exact_mod_cast hhd
  have hcapDR : (0 : ℝ) < capD := by exact_mod_cast hcapD
  have hDn_nn : (0 : ℝ) ≤ (Dn : ℝ) / Dd := by positivity
  by_cases hcond : sn * capD < capN * sd ∧ sn * hd * Dn < hn * sd * Dd
  · have hbl1 : (Nat.blt (sn * capD) (capN * sd) && Nat.blt (sn * hd * Dn) (hn * sd * Dd)) = true := by
      rw [Nat.blt_eq.mpr hcond.1, Nat.blt_eq.mpr hcond.2]
      rfl
    rw [hbl1]; dsimp only
    set surpN := hn * sd * Dd - sn * hd * Dn
    set surpD := hd * sd * Dd
    have hsurpD_pos : 0 < surpD := Nat.mul_pos (Nat.mul_pos hhd hsd) hDd
    have hsurpD_R : (0 : ℝ) < surpD := by exact_mod_cast hsurpD_pos
    have hsurpN_pos : 0 < surpN := by omega
    have hbDR : (0 : ℝ) < bestD := by exact_mod_cast hdom.1
    have hsurp_eq : (surpN : ℝ) / surpD = (hn : ℝ) / hd - ((Dn : ℝ) / Dd) * ((sn : ℝ) / sd) := by
      dsimp only [surpN, surpD]
      rw [Nat.cast_sub (by omega)]
      push_cast; field_simp
    have hx_bound : ∀ (x_size w_x : ℝ), (sn : ℝ) / sd < x_size → w_x ≤ (hn : ℝ) / hd →
        w_x - ((Dn : ℝ) / Dd) * x_size ≤ (surpN : ℝ) / surpD := by
      intro x_size w_x hx_gt hwx
      have h3 : ((Dn : ℝ) / Dd) * ((sn : ℝ) / sd) ≤ ((Dn : ℝ) / Dd) * x_size :=
        mul_le_mul_of_nonneg_left hx_gt.le hDn_nn
      linarith [hsurp_eq]
    cases hcmp : Nat.blt (bestN * surpD) (surpN * bestD)
    · dsimp only
      have hge_nat : surpN * bestD ≤ bestN * surpD := by
        have hn' : ¬ (bestN * surpD < surpN * bestD) := fun hl => by
          rw [Nat.blt_eq.mpr hl] at hcmp; cases hcmp
        omega
      have hsurp_le_best : (surpN : ℝ) / surpD ≤ (bestN : ℝ) / bestD := by
        rw [div_le_div_iff₀ hsurpD_R hbDR]; exact_mod_cast hge_nat
      have hbN_pos : 0 < bestN := by
        have hpos : 0 < surpN * bestD := Nat.mul_pos hsurpN_pos hdom.1
        by_contra hb0
        have hb0' : bestN = 0 := by omega
        rw [hb0', Nat.zero_mul] at hge_nat; omega
      refine ⟨domEx_mono hdom hlast, fun x_size w_x hx_gt _ hwx => Or.inr ?_⟩
      obtain ⟨e, he, ha, hb, hc, hd, eqv⟩ := hdom.2.2 hbN_pos
      refine ⟨e, he, ha, hb, hc, lt_of_le_of_lt (le_trans hd hlast) hx_gt, ?_⟩
      rw [eqv]
      exact le_trans (hx_bound x_size w_x hx_gt hwx) hsurp_le_best
    · dsimp only
      have hdom' : DomEx ((sn : ℝ) / sd) surpN surpD ((sn, sd, surpN, surpD) :: acc) := by
        refine ⟨hsurpD_pos, fun e he => ?_, fun _ => ⟨(sn, sd, surpN, surpD), by simp, hsn, hsd, hsurpD_pos, le_rfl, rfl⟩⟩
        rcases List.mem_cons.1 he with rfl | he'
        · exact ⟨hsn, hsd, hsurpD_pos, le_rfl⟩
        · have h0 := hdom.2.1 e he'
          exact ⟨h0.1, h0.2.1, h0.2.2.1, le_trans h0.2.2.2 hlast⟩
      refine ⟨hdom', fun x_size w_x hx_gt _ hwx => Or.inr ⟨(sn, sd, surpN, surpD), by simp, hsn, hsd, hsurpD_pos, hx_gt, hx_bound x_size w_x hx_gt hwx⟩⟩
  · have hbl_false : (Nat.blt (sn * capD) (capN * sd) && Nat.blt (sn * hd * Dn) (hn * sd * Dd)) = false := by
      cases hb1 : Nat.blt (sn * capD) (capN * sd) <;> cases hb2 : Nat.blt (sn * hd * Dn) (hn * sd * Dd)
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨Nat.ble_eq.mp hb1, Nat.ble_eq.mp hb2⟩ hcond
    rw [hbl_false]; dsimp only
    refine ⟨domEx_mono hdom hlast, fun x_size w_x hx_gt hx_cap hwx => ?_⟩
    have hlt_nat : sn * capD < capN * sd := by
      have hreal : (sn : ℝ) / sd < (capN : ℝ) / capD := lt_of_lt_of_le hx_gt hx_cap
      rw [div_lt_div_iff₀ hsdR hcapDR] at hreal
      exact_mod_cast hreal
    have hhn_le : hn * sd * Dd ≤ sn * hd * Dn := by
      by_contra hn_gt; exact hcond ⟨hlt_nat, by omega⟩
    have hhn_R : (hn : ℝ) / hd ≤ ((Dn : ℝ) / Dd) * ((sn : ℝ) / sd) := by
      rw [div_mul_div_comm, div_le_div_iff₀ hhdR (mul_pos hDdR hsdR)]
      have hcast : (hn : ℝ) * (Dd * sd) ≤ Dn * sn * hd := by exact_mod_cast (by nlinarith : hn * (Dd * sd) ≤ Dn * sn * hd)
      linarith
    have h3 : ((Dn : ℝ) / Dd) * ((sn : ℝ) / sd) ≤ ((Dn : ℝ) / Dd) * x_size :=
      mul_le_mul_of_nonneg_left hx_gt.le hDn_nn
    left; linarith

lemma scanBlockInt_seen_mono (r : DualRow) (wLo wHi Dint : Nat) :
    ∀ cs bU aU bG aG sK sA,
    let res := scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA
    (res.1 = true → sK = true ∨ ∃ c ∈ cs, c.j = r.k ∧ checkThrClass r c = true) ∧
    (res.2.1 = true → sA = true ∨ ∃ c ∈ cs, 0 < r.anc ∧ c.j = r.anc ∧ checkAncClass r c = true)
  | [], bU, aU, bG, aG, sK, sA => by
    simp [scanBlockInt]
  | c :: cs, bU, aU, bG, aG, sK, sA => by
    rcases c with ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩
    dsimp only [scanBlockInt]
    cases hlt : Nat.blt r.k j
    · dsimp only
      cases heq : Nat.beq j r.k
      · dsimp only
        cases hanc : Nat.blt 0 r.anc && Nat.beq j r.anc
        · dsimp only
          refine ⟨fun h1 => Or.elim ((scanBlockInt_seen_mono r wLo wHi Dint cs _ _ bG aG sK sA).1 h1)
              Or.inl (fun ⟨c', hc', h⟩ => Or.inr ⟨c', by simp [hc'], h⟩),
            fun h2 => Or.elim ((scanBlockInt_seen_mono r wLo wHi Dint cs _ _ bG aG sK sA).2 h2)
              Or.inl (fun ⟨c', hc', h⟩ => Or.inr ⟨c', by simp [hc'], h⟩)⟩
        · dsimp only
          simp only [Bool.and_eq_true, Nat.blt, Nat.ble_eq, Nat.beq_eq] at hanc
          cases hca : checkAncClass r ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩
          · simp
          · dsimp only
            refine ⟨fun h1 => Or.elim ((scanBlockInt_seen_mono r wLo wHi Dint cs _ _ bG aG sK true).1 h1)
                Or.inl (fun ⟨c', hc', h⟩ => Or.inr ⟨c', by simp [hc'], h⟩),
              fun _ => Or.inr ⟨⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩, by simp, hanc.1, hanc.2, hca⟩⟩
      · dsimp only
        have hjrk : j = r.k := Nat.eq_of_beq_eq_true heq
        cases hct : checkThrClass r ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩
        · simp
        · dsimp only
          cases h342 : Nat.ble r.k 342 <;> dsimp only
          · refine ⟨fun _ => Or.inr ⟨⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩, by simp, hjrk, hct⟩,
              fun h2 => Or.elim ((scanBlockInt_seen_mono r wLo wHi Dint cs _ _ 0 _ true sA).2 h2)
                Or.inl (fun ⟨c', hc', h⟩ => Or.inr ⟨c', by simp [hc'], h⟩)⟩
          · refine ⟨fun _ => Or.inr ⟨⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩, by simp, hjrk, hct⟩,
              fun h2 => Or.elim ((scanBlockInt_seen_mono r wLo wHi Dint cs _ _ 0 _ true sA).2 h2)
                Or.inl (fun ⟨c', hc', h⟩ => Or.inr ⟨c', by simp [hc'], h⟩)⟩
    · dsimp only
      cases hby : Nat.blt (bjn * r.yd) (r.yn * bjd)
      · simp
      · dsimp only
        refine ⟨fun h1 => Or.elim ((scanBlockInt_seen_mono r wLo wHi Dint cs _ _ _ _ sK sA).1 h1)
            Or.inl (fun ⟨c', hc', h⟩ => Or.inr ⟨c', by simp [hc'], h⟩),
          fun h2 => Or.elim ((scanBlockInt_seen_mono r wLo wHi Dint cs _ _ _ _ sK sA).2 h2)
            Or.inl (fun ⟨c', hc', h⟩ => Or.inr ⟨c', by simp [hc'], h⟩)⟩

lemma scanBlocksInt_meta (r : DualRow) (wLo wHi Dint : Nat) :
    ∀ blocks bU aU bG aG sK sA,
    let res := scanBlocksInt r wLo wHi Dint blocks bU aU bG aG sK sA
    (res.1 = true → sK = true ∨ ∃ c ∈ flatCls blocks, c.j = r.k ∧ checkThrClass r c = true) ∧
    (res.2.1 = true → sA = true ∨ ∃ c ∈ flatCls blocks, 0 < r.anc ∧ c.j = r.anc ∧ checkAncClass r c = true)
  | [], bU, aU, bG, aG, sK, sA => by
    simp [scanBlocksInt, flatCls]
  | (minJ, cs) :: rest, bU, aU, bG, aG, sK, sA => by
    have hb := scanBlockInt_seen_mono r wLo wHi Dint cs bU aU bG aG sK sA
    dsimp only [scanBlocksInt]
    have ih := scanBlocksInt_meta r wLo wHi Dint rest
      (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.2.1
      (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.2.2.1
      (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.2.2.2.1
      (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.2.2.2.2
      (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).1
      (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.1
    refine ⟨?_, ?_⟩
    · intro h1
      rcases ih.1 h1 with hsK' | ⟨c, hc, h⟩
      · rcases hb.1 hsK' with hsK | ⟨c, hc, h⟩
        · exact Or.inl hsK
        · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; left; exact hc, h⟩
      · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; right; exact hc, h⟩
    · intro h2
      rcases ih.2 h2 with hsA' | ⟨c, hc, h⟩
      · rcases hb.2 hsA' with hsA | ⟨c, hc, h⟩
        · exact Or.inl hsA
        · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; left; exact hc, h⟩
      · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; right; exact hc, h⟩

lemma initClassValid_pos (hrows : checkAllRowsOK = true) {c : ClassSt} (hcv : initClassValid c) :
    0 < c.bjn ∧ 0 < c.bjd ∧ 0 < c.ubn ∧ 0 < c.ubd ∧
    (c.bjn : ℝ) / c.bjd = tbl.b c.j ∧ (c.ubn : ℝ) / c.ubd = tbl.ub c.j := by
  have hinfo := checkAllRowsOK_spec hrows
  have hb := hinfo.bPos (bL.getD c.j (0, 1)) (getD_mem (by rw [hinfo.bLen]; have := hcv.2.1; omega))
  have hub := hinfo.bPos (bL.getD (c.j - 1) (0, 1)) (getD_mem (by rw [hinfo.bLen]; have := hcv.1; have := hcv.2.1; omega))
  have hbEq := hcv.2.2.1
  have hubEq := hcv.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hbEq] at hb; exact hb.2.1
  · rw [← hbEq] at hb; exact hb.1
  · rw [← hubEq] at hub; exact hub.2.1
  · rw [← hubEq] at hub; exact hub.1
  · show (c.bjn : ℝ) / c.bjd = q (bL.getD c.j (0, 1))
    rw [← hbEq]; rfl
  · show (c.ubn : ℝ) / c.ubd = q (bL.getD (c.j - 1) (0, 1))
    rw [← hubEq]; rfl

lemma tbl_d_eq_of_initClassValid (hrows : checkAllRowsOK = true) {c : ClassSt} (hcv : initClassValid c)
    (h342 : c.j ≤ 342) : tbl.d c.j = (c.dn : ℝ) / c.dd := by
  have hinfo := checkAllRowsOK_spec hrows
  have hrok := (hinfo.rowOKAll c.j hcv.1 (by omega)).1
  obtain ⟨hD, hnd, _, hall⟩ := rowOK_parts hrok
  obtain ⟨hdd, hdn, _, _⟩ := hcv.2.2.2.2.2.2.1 h342
  show (if 2 ≤ c.j ∧ c.j ≤ 342 then lookup (classRow c.j).2 2 else 1) = _
  rw [ite_eq_left ⟨hcv.1, h342⟩, hdd, hdn]
  exact lookup_two_eq_dNum_aux (classRow c.j).1 hD (classRow c.j).2 hnd hall

lemma chkBasicRow_facts (r : DualRow) (prevYn prevYd fn fd : Nat) (todo : List EvItem)
    (h : checkBasicRow r prevYn prevYd fn fd todo = true) :
    0 < r.xd ∧ 0 < r.yd ∧ 0 < r.ud ∧ 0 < r.vd ∧ 0 < r.wd ∧ 0 < fd ∧
    r.xn * r.yd < r.yn * r.xd ∧
    r.xn * prevYd = prevYn * r.xd ∧
    2 * r.yn ≤ r.yd ∧
    r.un * r.vd ≤ r.vn * r.ud ∧
    r.vn ≤ r.vd ∧ r.wn ≤ r.wd ∧ fd ≤ fn ∧
    (∀ ev ∈ todo.head?, r.yn * ev.bpd ≤ ev.bpn * r.yd) ∧
    (r.k = 984 ∨ (2 ≤ r.k ∧ r.k ≤ 983)) ∧
    (0 < r.anc → 2 ≤ r.anc ∧ r.anc ≤ 342 ∧ r.anc < r.k ∧ 3 * r.yn ≤ r.yd) := by
  unfold checkBasicRow at h
  simp only [Bool.and_eq_true, Nat.blt, Nat.ble_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hxd, hyd⟩, hud⟩, hvd⟩, hwd⟩, hfd⟩, hxy⟩, hprev⟩, h2y⟩, huv⟩, hv1⟩, hw1⟩, hf1⟩, htodo⟩, hk⟩, hanc⟩
  refine ⟨hxd, hyd, hud, hvd, hwd, hfd, hxy, hprev, h2y, huv, hv1, hw1, hf1, ?_, ?_, ?_⟩
  · intro ev hev
    cases todo with
    | nil => cases hev
    | cons a _ =>
      simp only [List.head?, Option.mem_def, Option.some.injEq] at hev
      rcases hev with rfl
      exact Nat.ble_eq.mp htodo
  · cases h904 : Nat.beq r.k 984
    · rw [h904] at hk; right
      simpa only [Bool.and_eq_true, Nat.ble_eq] using hk
    · left; exact Nat.eq_of_beq_eq_true h904
  · intro hpos
    have hb : (Nat.succ 0).ble r.anc = true := Nat.ble_eq.mpr hpos
    rw [hb] at hanc
    have ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ : ((2 ≤ r.anc ∧ r.anc ≤ 342) ∧ r.anc.succ ≤ r.k) ∧ 3 * r.yn ≤ r.yd := by
      simpa only [Bool.and_eq_true, Nat.ble_eq] using hanc
    exact ⟨h1, h2, h3, h4⟩

lemma chkThrClass_facts (hrows : checkAllRowsOK = true) (r : DualRow) {c : ClassSt}
    (hcv : initClassValid c) (h : checkThrClass r c = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hxpos : 0 < r.xd) (hypos : 0 < r.yd) (hupos : 0 < r.ud) (hvpos : 0 < r.vd) (hwpos : 0 < r.wd)
    (hwn : r.wn ≤ r.wd) :
    tbl.b c.j < t ∧ t ≤ tbl.ub c.j ∧
    ((c.bjn : ℝ) / c.bjd ≤ (r.xn : ℝ) / r.xd) ∧ ((r.yn : ℝ) / r.yd ≤ (c.ubn : ℝ) / c.ubd) ∧
    (c.j = r.k → r.k ≤ 342 →
      1 ≤ (1 + tbl.d c.j) * ((r.un : ℝ) / r.ud) + (1 - tbl.d c.j) * ((r.wn : ℝ) / r.wd) ∧
      1 ≤ tbl.d c.j * ((r.un : ℝ) / r.ud) + ((r.vn : ℝ) / r.vd) ∧
      1 ≤ (1 - tbl.d c.j) * ((r.vn : ℝ) / r.vd) + 2 * tbl.d c.j * ((r.un : ℝ) / r.ud) +
        tbl.d c.j * (1 - (r.wn : ℝ) / r.wd)) := by
  have hp := initClassValid_pos hrows hcv
  unfold checkThrClass at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨hb, hu⟩, hdual⟩
  have hbx : (c.bjn : ℝ) / c.bjd ≤ (r.xn : ℝ) / r.xd := by
    rw [div_le_div_iff₀ (by exact_mod_cast hp.2.1) (by exact_mod_cast hxpos)]
    exact_mod_cast hb
  have hyu : (r.yn : ℝ) / r.yd ≤ (c.ubn : ℝ) / c.ubd := by
    rw [div_le_div_iff₀ (by exact_mod_cast hypos) (by exact_mod_cast hp.2.2.2.1)]
    exact_mod_cast hu
  refine ⟨by rw [← hp.2.2.2.2.1]; exact lt_of_le_of_lt hbx ht_lo,
          by rw [← hp.2.2.2.2.2]; exact le_trans ht_hi.le hyu,
          hbx, hyu, ?_⟩
  intro hjk hr342
  have hble : Nat.ble r.k 342 = true := Nat.ble_eq.mpr hr342
  rw [hble] at hdual
  simp only [Bool.and_eq_true, Nat.blt, Nat.ble_eq] at hdual
  rcases hdual with ⟨⟨⟨⟨hdd_pos, hdn_le⟩, hd1⟩, hd2⟩, hd3⟩
  have hcj342 : c.j ≤ 342 := by omega
  rw [tbl_d_eq_of_initClassValid hrows hcv hcj342]
  have hddR : (0 : ℝ) < c.dd := by exact_mod_cast hdd_pos
  have hudR : (0 : ℝ) < r.ud := by exact_mod_cast hupos
  have hvdR : (0 : ℝ) < r.vd := by exact_mod_cast hvpos
  have hwdR : (0 : ℝ) < r.wd := by exact_mod_cast hwpos
  have hhd1 : (c.dd : ℝ) * r.ud * r.wd ≤
      (c.dd + c.dn) * r.un * r.wd + (c.dd - c.dn) * r.wn * r.ud := by
    have hnat : ((c.dd * r.ud * r.wd : Nat) : ℝ) ≤
        (((c.dd + c.dn) * r.un * r.wd + (c.dd - c.dn) * r.wn * r.ud : Nat) : ℝ) := by exact_mod_cast hd1
    push_cast [Nat.cast_sub hdn_le] at hnat ⊢; linarith
  have hhd2 : (c.dd : ℝ) * r.ud * r.vd ≤ (c.dn : ℝ) * r.un * r.vd + c.dd * r.vn * r.ud := by
    have hnat : ((c.dd * r.ud * r.vd : Nat) : ℝ) ≤
        ((c.dn * r.un * r.vd + c.dd * r.vn * r.ud : Nat) : ℝ) := by exact_mod_cast hd2
    push_cast at hnat; linarith
  have hhd3 : (c.dd : ℝ) * r.vd * r.ud * r.wd ≤
      (c.dd - c.dn) * r.vn * r.ud * r.wd + 2 * c.dn * r.un * r.vd * r.wd +
        c.dn * (r.wd - r.wn) * r.vd * r.ud := by
    have hnat : ((c.dd * r.vd * r.ud * r.wd : Nat) : ℝ) ≤
        (((c.dd - c.dn) * r.vn * r.ud * r.wd + 2 * c.dn * r.un * r.vd * r.wd +
          c.dn * (r.wd - r.wn) * r.vd * r.ud : Nat) : ℝ) := by exact_mod_cast hd3
    push_cast [Nat.cast_sub hdn_le, Nat.cast_sub hwn] at hnat ⊢; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [show (1 + (c.dn : ℝ) / c.dd) * ((r.un : ℝ) / r.ud) + (1 - (c.dn : ℝ) / c.dd) * ((r.wn : ℝ) / r.wd) =
        ((c.dd + c.dn) * r.un * r.wd + (c.dd - c.dn) * r.wn * r.ud) / (c.dd * r.ud * r.wd) by field_simp]
    rw [one_le_div (by positivity)]; exact hhd1
  · rw [show ((c.dn : ℝ) / c.dd) * ((r.un : ℝ) / r.ud) + ((r.vn : ℝ) / r.vd) =
        (c.dn * r.un * r.vd + c.dd * r.vn * r.ud) / (c.dd * r.ud * r.vd) by field_simp]
    rw [one_le_div (by positivity)]; exact hhd2
  · rw [show (1 - (c.dn : ℝ) / c.dd) * ((r.vn : ℝ) / r.vd) +
        2 * ((c.dn : ℝ) / c.dd) * ((r.un : ℝ) / r.ud) + ((c.dn : ℝ) / c.dd) * (1 - (r.wn : ℝ) / r.wd) =
        ((c.dd - c.dn) * r.vn * r.ud * r.wd + 2 * c.dn * r.un * r.vd * r.wd +
          c.dn * (r.wd - r.wn) * r.vd * r.ud) / (c.dd * r.vd * r.ud * r.wd) by field_simp]
    rw [one_le_div (by positivity)]; exact hhd3

lemma chkAncClass_facts (hrows : checkAllRowsOK = true) (r : DualRow) {c : ClassSt}
    (hcv : initClassValid c) (h : checkAncClass r c = true) (h342 : c.j ≤ 342)
    (hxpos : 0 < r.xd) (hypos : 0 < r.yd) (hwpos : 0 < r.wd) (hwn : r.wn ≤ r.wd) :
    let gn := r.yd * c.ubd - r.yn * c.ubd - c.ubn * r.yd
    let gd := r.yd * c.ubd
    let bnNum := (r.wd - r.wn) * (gn * c.bjd - c.bjn * gd)
    let bnDen := r.wd * gd * c.bjd
    let ancD := (c.dd + c.dn) * bnDen
    let lowN := c.dd * bnDen - c.dn * bnNum
    let hiN := c.dd * bnDen + c.dd * bnNum
    0 < gn ∧ 0 < gd ∧ 0 < ancD ∧
    1 - 2 * tbl.ub c.j ≤ (r.xn : ℝ) / r.xd ∧
    tbl.b c.j < tbl.ancG ((r.yn : ℝ) / r.yd) c.j ∧
    tbl.ancG ((r.yn : ℝ) / r.yd) c.j = (gn : ℝ) / gd ∧
    (gn : ℝ) / gd < tbl.ub c.j ∧
    tbl.zA ((r.yn : ℝ) / r.yd) ((r.wn : ℝ) / r.wd) c.j = (lowN : ℝ) / ancD ∧
    tbl.zA ((r.yn : ℝ) / r.yd) ((r.wn : ℝ) / r.wd) c.j +
      tbl.ancB ((r.yn : ℝ) / r.yd) ((r.wn : ℝ) / r.wd) c.j = (hiN : ℝ) / ancD := by
  have hp := initClassValid_pos hrows hcv
  unfold checkAncClass at h
  simp only [Bool.and_eq_true, Nat.blt, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨⟨_, hsub_g⟩, hx_ub⟩, hdd_pos⟩, hdn_le⟩, ⟨⟨hbg, hgu⟩, hbn_le⟩⟩
  dsimp only
  set gn := r.yd * c.ubd - r.yn * c.ubd - c.ubn * r.yd
  set gd := r.yd * c.ubd
  set bnNum := (r.wd - r.wn) * (gn * c.bjd - c.bjn * gd)
  set bnDen := r.wd * gd * c.bjd
  set ancD := (c.dd + c.dn) * bnDen
  set lowN := c.dd * bnDen - c.dn * bnNum
  set hiN := c.dd * bnDen + c.dd * bnNum
  have hgn_pos : 0 < gn := by
    by_contra hgn0
    have hz : gn = 0 := by omega
    rw [hz, Nat.zero_mul] at hbg; omega
  have hgd_pos : 0 < gd := Nat.mul_pos hypos hp.2.2.2.1
  have hbnDen_pos : 0 < bnDen := Nat.mul_pos (Nat.mul_pos hwpos hgd_pos) hp.2.1
  have hancD_pos : 0 < ancD := Nat.mul_pos (by omega) hbnDen_pos
  have hgx_R : (gn : ℝ) / gd = tbl.ancG ((r.yn : ℝ) / r.yd) c.j := by
    unfold Table.ancG
    rw [← hp.2.2.2.2.2]
    dsimp only [gn, gd]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have hydR : (r.yd : ℝ) ≠ 0 := by exact_mod_cast hypos.ne'
    have hubR : (c.ubd : ℝ) ≠ 0 := by exact_mod_cast hp.2.2.2.1.ne'
    push_cast; field_simp
  have hb_lt_g : tbl.b c.j < (gn : ℝ) / gd := by
    rw [← hp.2.2.2.2.1, div_lt_div_iff₀ (by exact_mod_cast hp.2.1) (by exact_mod_cast hgd_pos)]
    exact_mod_cast hbg
  have hg_lt_ub : (gn : ℝ) / gd < tbl.ub c.j := by
    rw [← hp.2.2.2.2.2, div_lt_div_iff₀ (by exact_mod_cast hgd_pos) (by exact_mod_cast hp.2.2.2.1)]
    exact_mod_cast hgu
  have hancB_eq : tbl.ancB ((r.yn : ℝ) / r.yd) ((r.wn : ℝ) / r.wd) c.j = (bnNum : ℝ) / bnDen := by
    unfold Table.ancB
    rw [← hgx_R, ← hp.2.2.2.2.1]
    dsimp only [bnNum, bnDen]
    have hwdR : (r.wd : ℝ) ≠ 0 := by exact_mod_cast hwpos.ne'
    have hgdR : (gd : ℝ) ≠ 0 := by exact_mod_cast hgd_pos.ne'
    have hbjdR : (c.bjd : ℝ) ≠ 0 := by exact_mod_cast hp.2.1.ne'
    push_cast [Nat.cast_sub hwn, Nat.cast_sub (by omega : c.bjn * gd ≤ gn * c.bjd)]
    field_simp
  have hd_eq := tbl_d_eq_of_initClassValid hrows hcv h342
  have hzA_eq : tbl.zA ((r.yn : ℝ) / r.yd) ((r.wn : ℝ) / r.wd) c.j = (lowN : ℝ) / ancD := by
    unfold Table.zA
    rw [hancB_eq, hd_eq]
    dsimp only [lowN, ancD]
    have hdd0 : 0 < c.dd := hdd_pos
    have hddR : (c.dd : ℝ) ≠ 0 := by exact_mod_cast hdd0.ne'
    have hbnDR : (bnDen : ℝ) ≠ 0 := by exact_mod_cast hbnDen_pos.ne'
    have hsumR : (c.dd : ℝ) + c.dn ≠ 0 := by positivity
    push_cast [Nat.cast_sub (by omega : c.dn * bnNum ≤ c.dd * bnDen)]
    field_simp
  refine ⟨hgn_pos, hgd_pos, hancD_pos, ?_, by rw [← hgx_R]; exact hb_lt_g, hgx_R.symm, hg_lt_ub, hzA_eq, ?_⟩
  · rw [← hp.2.2.2.2.2]
    have hx_R : (r.xd : ℝ) * c.ubd ≤ r.xn * c.ubd + 2 * c.ubn * r.xd := by exact_mod_cast hx_ub
    have hden_pos : (0 : ℝ) < r.xd * c.ubd := mul_pos (by exact_mod_cast hxpos) (by exact_mod_cast hp.2.2.2.1)
    rw [show (1 - 2 * ((c.ubn : ℝ) / c.ubd)) = (r.xd * c.ubd - 2 * c.ubn * r.xd) / (r.xd * c.ubd) by
      have : (r.xd : ℝ) ≠ 0 := by exact_mod_cast hxpos.ne'
      have : (c.ubd : ℝ) ≠ 0 := by exact_mod_cast hp.2.2.2.1.ne'
      field_simp]
    rw [show (r.xn : ℝ) / r.xd = (r.xn * c.ubd) / (r.xd * c.ubd) by
      have : (c.ubd : ℝ) ≠ 0 := by exact_mod_cast hp.2.2.2.1.ne'
      field_simp]
    rw [div_le_div_iff_of_pos_right hden_pos]
    linarith
  · rw [hzA_eq, hancB_eq]
    dsimp only [lowN, hiN, ancD]
    have hbnDR : (bnDen : ℝ) ≠ 0 := by exact_mod_cast hbnDen_pos.ne'
    have hsumR : (c.dd : ℝ) + c.dn ≠ 0 := by positivity
    push_cast [Nat.cast_sub (by omega : c.dn * bnNum ≤ c.dd * bnDen)]
    field_simp; ring

lemma scan_classes_all_props (hrows : checkAllRowsOK = true) {r : DualRow} {blocks : List (Nat × List ClassSt)}
    (hskel : sameSkeleton initSweepState.blocks blocks)
    (hxpos : 0 < r.xd) (hypos : 0 < r.yd) (hxy : r.xn * r.yd < r.yn * r.xd)
    (_hrk903 : r.k = 984 ∨ (2 ≤ r.k ∧ r.k ≤ 983))
    {wLo wHi Dint : Nat} {uEnts gEnts : List (Nat × Nat × Nat)}
    (hscan : scanBlocksInt r wLo wHi Dint blocks 0 [] 0 [] (Nat.beq r.k 984) (Nat.beq r.anc 0) =
      (true, true, uEnts, gEnts)) :
    (∀ c ∈ flatCls blocks, initClassValid c) ∧
    ((flatCls blocks).map (·.j)).Pairwise (· > ·) ∧
    ((flatCls blocks).map (·.j)).Nodup ∧
    (r.k ≤ 983 → ∃ c ∈ flatCls blocks, c.j = r.k ∧ checkThrClass r c = true) ∧
    (0 < r.anc → ∃ c ∈ flatCls blocks, c.j = r.anc ∧ checkAncClass r c = true) ∧
    (∀ c ∈ flatCls blocks,
      (r.k < c.j → c.bjn * r.yd < r.yn * c.bjd) ∧
      (c.j = r.k → checkThrClass r c = true) ∧
      (0 < r.anc ∧ c.j = r.anc → checkAncClass r c = true)) := by
  have hspec := initSweepState_spec hrows
  have hcv_all : ∀ c ∈ flatCls blocks, initClassValid c := fun c hc => by
    obtain ⟨c₀, hc₀, hm⟩ := forall₂_mem_right (sameSkeleton_flatCls_forall hskel) c hc
    exact sameClsMeta_initClassValid hm (hspec.2.2.1 c₀ hc₀).1
  have hmapj : (flatCls blocks).map (·.j) = (List.range' 2 982).reverse := by
    rw [← flatCls_j_map_eq hskel, hspec.1]
  have hpw : ((flatCls blocks).map (·.j)).Pairwise (· > ·) := by
    rw [hmapj]; exact range_desc_pairwise 2 982
  have hnd : ((flatCls blocks).map (·.j)).Nodup := by
    rw [hmapj, List.nodup_reverse]; exact List.nodup_range'
  have hm := scanBlocksInt_meta r wLo wHi Dint blocks 0 [] 0 [] (Nat.beq r.k 984) (Nat.beq r.anc 0)
  have hs1 : (scanBlocksInt r wLo wHi Dint blocks 0 [] 0 [] (Nat.beq r.k 984) (Nat.beq r.anc 0)).1 = true := by
    rw [hscan]
  have hs2 : (scanBlocksInt r wLo wHi Dint blocks 0 [] 0 [] (Nat.beq r.k 984) (Nat.beq r.anc 0)).2.1 = true := by
    rw [hscan]
  have hk_ex : r.k ≤ 983 → ∃ c ∈ flatCls blocks, c.j = r.k ∧ checkThrClass r c = true := by
    intro hrk
    rcases hm.1 hs1 with h904 | hfound
    · have := Nat.eq_of_beq_eq_true h904; omega
    · exact hfound
  have ha_ex : 0 < r.anc → ∃ c ∈ flatCls blocks, c.j = r.anc ∧ checkAncClass r c = true := by
    intro hanc
    rcases hm.2 hs2 with ha0 | hfound
    · have := Nat.eq_of_beq_eq_true ha0; omega
    · exact let ⟨c, hc, _, h2, h3⟩ := hfound; ⟨c, hc, h2, h3⟩
  refine ⟨hcv_all, hpw, hnd, hk_ex, ha_ex, fun c hc => ⟨?_, ?_, ?_⟩⟩
  · intro hlt
    have hcv := hcv_all c hc
    have hcp := initClassValid_pos hrows hcv
    have hrk' : r.k ≤ 983 := by have := hcv.2.1; omega
    obtain ⟨cK, hcK, hKeq, hKthr⟩ := hk_ex hrk'
    have hKcv := hcv_all cK hcK
    have hKp := initClassValid_pos hrows hKcv
    have hKb : (cK.bjn : ℝ) / cK.bjd ≤ (r.xn : ℝ) / r.xd := by
      unfold checkThrClass at hKthr
      simp only [Bool.and_eq_true, Nat.ble_eq] at hKthr
      rw [div_le_div_iff₀ (by exact_mod_cast hKp.2.1) (by exact_mod_cast hxpos)]
      exact_mod_cast hKthr.1.1
    have hxyR : (r.xn : ℝ) / r.xd < (r.yn : ℝ) / r.yd := by
      rw [div_lt_div_iff₀ (by exact_mod_cast hxpos) (by exact_mod_cast hypos)]
      exact_mod_cast hxy
    have hlt_b : tbl.b c.j < tbl.b cK.j := by
      exact tbl_WF.b_strict (by rw [hKeq]; exact hlt) (by change c.j ≤ 983; exact hcv.2.1)
    have hcb : (c.bjn : ℝ) / c.bjd < (r.yn : ℝ) / r.yd := by
      calc (c.bjn : ℝ) / c.bjd = tbl.b c.j := hcp.2.2.2.2.1
        _ < tbl.b cK.j := hlt_b
        _ = (cK.bjn : ℝ) / cK.bjd := hKp.2.2.2.2.1.symm
        _ ≤ (r.xn : ℝ) / r.xd := hKb
        _ < (r.yn : ℝ) / r.yd := hxyR
    rw [div_lt_div_iff₀ (by exact_mod_cast hcp.2.1) (by exact_mod_cast hypos)] at hcb
    exact_mod_cast hcb
  · intro heq
    have hcv := hcv_all c hc
    obtain ⟨cK, hcK, hKeq, hKthr⟩ := hk_ex (by have := hcv.2.1; omega)
    have hc_eq : c = cK := by
      by_contra hne
      obtain ⟨pre, post, hsp⟩ := List.append_of_mem hc
      rw [hsp, List.map_append, List.map_cons, List.nodup_append] at hnd
      rw [hsp] at hcK
      rcases List.mem_append.1 hcK with hpre | hrest
      · exact hnd.2.2 cK.j (List.mem_map_of_mem hpre) c.j (by simp) (hKeq.trans heq.symm)
      · rcases List.mem_cons.1 hrest with rfl | hpost
        · exact hne rfl
        · exact (List.nodup_cons.1 hnd.2.1).1 ((hKeq.trans heq.symm) ▸ List.mem_map_of_mem hpost)
    rwa [hc_eq]
  · rintro ⟨ha, heq⟩
    obtain ⟨cA, hcA, hAeq, hAanc⟩ := ha_ex ha
    have hc_eq : c = cA := by
      by_contra hne
      obtain ⟨pre, post, hsp⟩ := List.append_of_mem hc
      rw [hsp, List.map_append, List.map_cons, List.nodup_append] at hnd
      rw [hsp] at hcA
      rcases List.mem_append.1 hcA with hpre | hrest
      · exact hnd.2.2 cA.j (List.mem_map_of_mem hpre) c.j (by simp) (hAeq.trans heq.symm)
      · rcases List.mem_cons.1 hrest with rfl | hpost
        · exact hne rfl
        · exact (List.nodup_cons.1 hnd.2.1).1 ((hAeq.trans heq.symm) ▸ List.mem_map_of_mem hpost)
    rwa [hc_eq]

lemma not_isThr_of_ne_k (hrows : checkAllRowsOK = true) {r : DualRow} {blocks : List (Nat × List ClassSt)}
    (hcv_all : ∀ c ∈ flatCls blocks, initClassValid c)
    (hk_ex : r.k ≤ 983 → ∃ c ∈ flatCls blocks, c.j = r.k ∧ checkThrClass r c = true)
    (hk904 : r.k = 984 → ∃ c0 ∈ flatCls blocks, c0.j = 983 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd)
    (hrk_le : r.k ≤ 984)
    (hxpos : 0 < r.xd) (hypos : 0 < r.yd) {t : ℝ}
    (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    {j : Nat} (hne : j ≠ r.k) : ¬ tbl.IsThr t j := by
  intro hthr
  by_cases hr342 : r.k ≤ 342
  · obtain ⟨cK, hcK, hKeq, hKthr⟩ := hk_ex (by omega)
    have hKcv := hcv_all cK hcK
    have hKp := initClassValid_pos hrows hKcv
    unfold checkThrClass at hKthr
    simp only [Bool.and_eq_true, Nat.ble_eq] at hKthr
    have hb_le : tbl.b r.k ≤ (r.xn : ℝ) / r.xd := by
      rw [← hKeq, ← hKp.2.2.2.2.1, div_le_div_iff₀ (by exact_mod_cast hKp.2.1) (by exact_mod_cast hxpos)]
      exact_mod_cast hKthr.1.1
    have hu : (r.yn : ℝ) / r.yd ≤ tbl.ub r.k := by
      rw [← hKeq, ← hKp.2.2.2.2.2, div_le_div_iff₀ (by exact_mod_cast hypos) (by exact_mod_cast hKp.2.2.2.1)]
      exact_mod_cast hKthr.1.2
    have hK_thr : tbl.IsThr t r.k :=
      ⟨by rw [← hKeq]; exact hKcv.1, hr342, lt_of_le_of_lt hb_le ht_lo, le_trans ht_hi.le hu⟩
    exact hne (isThr_unique tbl_WF hthr hK_thr)
  · by_cases hr903 : r.k ≤ 983
    · obtain ⟨cK, hcK, hKeq, hKthr⟩ := hk_ex hr903
      have hKcv := hcv_all cK hcK
      have hKp := initClassValid_pos hrows hKcv
      unfold checkThrClass at hKthr
      simp only [Bool.and_eq_true, Nat.ble_eq] at hKthr
      have hu : (r.yn : ℝ) / r.yd ≤ tbl.ub r.k := by
        rw [← hKeq, ← hKp.2.2.2.2.2, div_le_div_iff₀ (by exact_mod_cast hypos) (by exact_mod_cast hKp.2.2.2.1)]
        exact_mod_cast hKthr.1.2
      have hle_b : tbl.ub r.k ≤ tbl.b j := by
        have hj342 : j ≤ 342 := hthr.2.1
        unfold Table.ub; exact tbl_WF.b_anti (by omega) (by change r.k - 1 ≤ 983; omega)
      linarith [hthr.2.2.1]
    · have hr904 : r.k = 984 := by omega
      obtain ⟨c0, hc0, hj0, hyn⟩ := hk904 hr904
      have hc0v := hcv_all c0 hc0
      have hc0p := initClassValid_pos hrows hc0v
      have hy_b : (r.yn : ℝ) / r.yd ≤ tbl.b 983 := by
        rw [← hj0, ← hc0p.2.2.2.2.1, div_le_div_iff₀ (by exact_mod_cast hypos) (by exact_mod_cast hc0p.2.1)]
        exact_mod_cast hyn
      have hle_b : tbl.b 983 ≤ tbl.b j := by
        have hj342 : j ≤ 342 := hthr.2.1
        exact tbl_WF.b_anti (by omega) (by change 983 ≤ 983; omega)
      linarith [hthr.2.2.1]

noncomputable def mkRP (r : DualRow) (fn fd : Nat) : RowParams where
  x := (r.xn : ℝ) / r.xd
  y := (r.yn : ℝ) / r.yd
  u := (r.un : ℝ) / r.ud
  v := (r.vn : ℝ) / r.vd
  w := (r.wn : ℝ) / r.wd
  f := (fn : ℝ) / fd
  anc := if 0 < r.anc then some r.anc else none

lemma class_wt_other (hrows : checkAllRowsOK = true) {st : SweepState} {done todo : List EvItem}
    (hinv : SweepInv st done todo) {t : ℝ} (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (r : DualRow) (fn fd : Nat) (_hwd : 0 < r.wd) (_hwn : r.wn ≤ r.wd)
    {c : ClassSt} (hc : c ∈ flatCls st.blocks)
    (hnot_thr : ¬ tbl.IsThr t c.j) (hnot_anc : (mkRP r fn fd).anc ≠ some c.j)
    {x : Item} (hbx : tbl.b c.j < x.size) (hxub : x.size ≤ tbl.ub c.j) :
    wt tbl t (mkRP r fn fd) x = ((c.P : ℝ) * (1 - (r.wn : ℝ) / r.wd) + (c.Q : ℝ) * ((r.wn : ℝ) / r.wd)) / c.M := by
  have hinfo := checkAllRowsOK_spec hrows
  obtain ⟨hcv, hsum⟩ := (charge_sum_eq_PQ hrows hinv t ((r.wn : ℝ) / r.wd) hd_lt ht_lt).1 c hc
  by_cases h342 : c.j ≤ 342
  · have hwl := tbl_WF.wt_large t (mkRP r fn fd) hcv.1 h342 hbx hxub
    rw [ite_eq_right hnot_thr, ite_eq_right hnot_anc] at hwl
    rw [hwl, zL_eq_classSum hinfo t ((mkRP r fn fd).w) hcv.1 h342]
    change (((classRow c.j).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t ((r.wn : ℝ) / r.wd) (e.1 * tbl.ub c.j))).sum) /
        (((classRow c.j).2.foldl (fun acc e => acc + e.1 * e.2.2.2) 0 : Nat) : ℝ) = _
    rw [hsum, ← hcv.2.2.2.2.1]
  · have h343 : 343 ≤ c.j := by omega
    have hws := tbl_WF.wt_small t (mkRP r fn fd) hcv.1 (by change 342 < c.j; omega) hcv.2.1 hbx hxub
    rw [hws, zS_eq_classSum hinfo t ((mkRP r fn fd).w) h343 hcv.2.1]
    change (((classRow c.j).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t ((r.wn : ℝ) / r.wd) (e.1 * tbl.ub c.j))).sum) /
        (((classRow c.j).2.foldl (fun acc e => acc + e.1 * e.2.2.2) 0 : Nat) : ℝ) = _
    rw [hsum, ← hcv.2.2.2.2.1]

end C94.Cert
