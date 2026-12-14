module
-- WU, v4.1. Indexing and finite sums adapted from C94.Target and C94.CertMaster.
-- Includes code derived from Will Kirschenman, Copyright 2026, Apache-2.0.
public import C94.Target

@[expose] public section


namespace C94.Temporal.Refinement
open Classical Finset C94.Cert
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000
attribute [local irreducible] propL bL resL

/-- X = J - 1 + ∑ (J-i). The second test clears the denominator in
    X ≥ (60/100)(m-1)J and avoids truncated subtraction on natural numbers. -/
def shapeOK (g : ℕ × List (ℕ × ℕ × ℕ × ℕ)) (b : ℕ × ℕ) : Bool :=
  let m := g.2.length
  let J := lmax (g.2.map (·.1))
  let s := (g.2.map (·.1)).sum
  decide (0 < b.2) && (g.2.all fun a => decide (1000*a.1*b.1 ≤ 349*b.2 → 100*a.1 ≤ 40*J)) &&
    decide (100 * (1 + s) + 60 * m * J ≤ 100 * (J + m * J) + 60 * J)

theorem shapes :
    (((propL.drop 341).take 641).zip (bL.drop 342)).all
      (fun p => shapeOK p.1.2 p.2) = true := by decide +kernel

private lemma getElem_drop_add {α : Type*} (l : List α) (d i k : Nat)
    (h1 : i < (l.drop d).length) (h2 : k < l.length) (hk : d + i = k) :
    (l.drop d)[i] = l[k] := by
  subst hk; rw [List.getElem_drop]

private lemma getElem_drop_take_add {α : Type*} (l : List α) (d n i k : Nat)
    (h1 : i < ((l.drop d).take n).length) (h2 : k < l.length) (hk : d + i = k) :
    ((l.drop d).take n)[i] = l[k] := by
  subst hk; rw [List.getElem_take, List.getElem_drop]



theorem shape {j : ℕ} (hjL : tbl.L < j) (hjM : j ≤ tbl.M) :
    let S := tbl.stypes j
    let J : ℝ := (S.max' (tbl_WF.stypes_ne j hjL hjM) : ℕ)
    (∀ i ∈ S, i * tbl.ub j ≤ 349/1000 → (i:ℝ) ≤ 40/100 * J) ∧
    60/100 * ((S.card:ℝ)-1) * J ≤ J-1 + ∑ i ∈ S, (J - i) := by
  change 342 < j at hjL
  change j ≤ 983 at hjM
  have hpLen := hpropKeys.1
  have hbLen := hB.2.2.1
  have hIdx : j-343 < (((propL.drop 341).take 641).zip (bL.drop 342)).length := by
    simp [hpLen,hbLen];omega
  have hs := List.all_eq_true.mp shapes _ (List.getElem_mem hIdx)
  rw [List.getElem_zip] at hs
  have hp_eq : (((propL.drop 341).take 641)[j - 343]'(by simp [hpLen]; omega)).2 = classRow j := by
    have hidx := getElem_drop_take_add propL 341 641 (j - 343) (j - 2)
      (by simp [hpLen]; omega) (by rw [hpLen]; omega) (by omega)
    rw [hidx, classRow_eq_getElem (by omega) (by omega)]
  have hb_eq : (bL.drop 342)[j - 343]'(by simp [hbLen]; omega) = bL.getD (j - 1) (0, 1) := by
    have hidx := getElem_drop_add bL 342 (j - 343) (j - 1)
      (by simp [hbLen]; omega) (by rw [hbLen]; omega) (by omega)
    rw [hidx, List.getD_eq_getElem _ _ (by rw [hbLen]; omega)]
  change shapeOK _ _ = true at hs
  rw [hp_eq, hb_eq] at hs

  set g := classRow j with hgdef
  have hrow : rowOK g = true := row_facts (j := j) hjL (by omega)
  obtain ⟨hnd, -⟩ := rowOK_spec hrow
  have hS : (tbl.stypes j).Nonempty := tbl_WF.stypes_ne j hjL hjM
  have hst : tbl.stypes j = (g.2.map (·.1)).toFinset := rfl
  have hne : g.2.map (·.1) ≠ [] := by
    intro h
    rw [hst, h] at hS
    simp at hS
  -- maximum
  have hmax : (tbl.stypes j).max' hS = lmax (g.2.map (·.1)) := by
    apply le_antisymm
    · apply Finset.max'_le; intro i hi; rw [hst, List.mem_toFinset] at hi; exact le_lmax _ i hi
    · apply Finset.le_max'; rw [hst, List.mem_toFinset]; exact lmax_mem _ hne
  -- cardinality
  have hcard : (tbl.stypes j).card = g.2.length := by
    rw [hst, List.toFinset_card_of_nodup hnd, List.length_map]
  -- the two sums
  set J := lmax (g.2.map (·.1))
  have hsum1 : ∑ i ∈ tbl.stypes j, ((J : ℝ) - i) =
      (g.2.length : ℝ) * (J : ℝ) - (((g.2.map (·.1)).sum : ℕ) : ℝ) := by
    rw [hst, List.sum_toFinset _ hnd, List.map_map]
    have : ∀ l : List (ℕ × ℕ × ℕ × ℕ), (l.map ((fun i : ℕ => (J : ℝ) - i) ∘ (·.1))).sum =
        (l.length : ℝ) * (J : ℝ) - (((l.map (·.1)).sum : ℕ) : ℝ) := by
      intro l; induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih,
          Function.comp]; push_cast; ring
    exact this g.2

  let b := bL.getD (j-1) (0,1)
  change shapeOK g b = true at hs
  simp only [shapeOK, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨hb, ha⟩, hc⟩ := hs
  have hc' : (100:ℝ) * (1 + ((g.2.map (·.1)).sum:ℕ)) + 60 * g.2.length * J ≤
      100 * ((J:ℝ) + g.2.length * (J:ℝ)) + 60 * J := by exact_mod_cast hc
  dsimp only
  rw [hmax, hcard, hsum1]
  constructor
  · intro i hi hv
    rw [hst, List.mem_toFinset, List.mem_map] at hi
    obtain ⟨entry,he,rfl⟩ := hi
    have ht := List.all_eq_true.mp ha entry he
    simp only [decide_eq_true_eq] at ht
    change (entry.1:ℝ) * ((b.1:ℝ) / b.2) ≤ 349/1000 at hv
    rw [← mul_div_assoc,div_le_iff₀ (by exact_mod_cast hb : (0:ℝ) < b.2)] at hv
    have hd : (1000:ℝ)*entry.1*b.1 ≤ 349*b.2 := by linarith only [hv]
    have hd' : 100*entry.1 ≤ 40*J := ht (by exact_mod_cast hd)
    have he' : (100:ℝ)*entry.1 ≤ 40*J := by exact_mod_cast hd'
    linarith only [he']
  · change (60:ℝ)/100 * ((g.2.length:ℝ)-1) * J ≤ (J:ℝ)-1 +
        ((g.2.length:ℝ) * J - (((g.2.map (·.1)).sum:ℕ):ℝ))
    linarith only [hc']
end
end C94.Temporal.Refinement
