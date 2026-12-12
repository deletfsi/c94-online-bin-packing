-- Modified for the 3,000-row C94 v1 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.PriceInfo

@[expose] public section
namespace C94.Cert
set_option Elab.async false
set_option maxRecDepth 200000
open Classical Finset

lemma dNumOfItems_zero_of_not_mem_two :
    ∀ l : List (Nat × Nat × Nat × Nat), (∀ e ∈ l, e.1 ≠ 2) → dNumOfItems l = 0
  | [], _ => rfl
  | e :: l, h => by
    have hne : e.1 ≠ 2 := h e (by simp)
    have hb : Nat.beq e.1 2 = false := nat_beq_false hne
    simp [dNumOfItems, hb, dNumOfItems_zero_of_not_mem_two l (fun e' he' => h e' (by simp [he']))]

lemma lookup_two_eq_dNum_aux (D : Nat) (hD : 0 < D) :
    ∀ l : List (Nat × Nat × Nat × Nat),
    (l.map (·.1)).Nodup →
    (∀ e ∈ l, 0 < e.2.2.1 ∧ e.2.1 * D = e.2.2.2 * e.2.2.1) →
    lookup l 2 = (dNumOfItems l : ℝ) / D
  | [], _, _ => by simp [lookup, dNumOfItems]
  | e :: l, hnd, hall => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have he := hall e (by simp)
    have ih := lookup_two_eq_dNum_aux D hD l hnd.2 (fun e' he' => hall e' (by simp [he']))
    have hshare : q (e.2.1, e.2.2.1) = (e.2.2.2 : ℝ) / D := by
      unfold q
      rw [div_eq_div_iff (by exact_mod_cast he.1.ne') (by exact_mod_cast hD.ne')]
      exact_mod_cast he.2
    by_cases he2 : e.1 = 2
    · have hnot : ∀ e' ∈ l, e'.1 ≠ 2 := fun e' he' h2 =>
        hnd.1 (he2 ▸ h2 ▸ List.mem_map_of_mem he')
      have hd0 := dNumOfItems_zero_of_not_mem_two l hnot
      have hb : Nat.beq e.1 2 = true := nat_beq_true he2
      have hlook : lookup (e :: l) 2 = q (e.2.1, e.2.2.1) := by
        simp [lookup, he2]
      rw [hlook, hshare]
      simp [dNumOfItems, hb]
    · have hb : Nat.beq e.1 2 = false := nat_beq_false he2
      have hlook : lookup (e :: l) 2 = lookup l 2 := by
        simp [lookup, he2]
      rw [hlook, ih]
      simp [dNumOfItems, hb]

lemma rowOK_parts {D : Nat} {l : List (Nat × Nat × Nat × Nat)} (h : rowOK (D, l) = true) :
    0 < D ∧ (l.map (·.1)).Nodup ∧ (l.map (·.2.2.2)).sum = D ∧
    (∀ e ∈ l, 0 < e.2.2.1 ∧ e.2.1 * D = e.2.2.2 * e.2.2.1) := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.2, h.1.2, fun e he => by simpa using h.1.1.2 e he⟩

lemma dNum_le_sum (l : List (Nat × Nat × Nat × Nat)) : dNumOfItems l ≤ (l.map (·.2.2.2)).sum := by
  induction l with
  | nil => simp [dNumOfItems]
  | cons e l ih =>
    simp only [dNumOfItems, List.map_cons, List.sum_cons]
    cases Nat.beq e.1 2 <;> dsimp only <;> omega

lemma M_eq_add_dNum : ∀ l : List (Nat × Nat × Nat × Nat),
    (l.map (·.1)).Nodup → (∀ e ∈ l, e.1 = 1 ∨ e.1 = 2) →
    (l.map (fun e => e.1 * e.2.2.2)).sum = (l.map (·.2.2.2)).sum + dNumOfItems l
  | [], _, _ => by simp [dNumOfItems]
  | e :: l, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have he := h e (by simp)
    have ih := M_eq_add_dNum l hnd.2 (fun e' he' => h e' (by simp [he']))
    rcases he with h1 | h2
    · have hb : Nat.beq e.1 2 = false := nat_beq_false (by omega)
      have hdcons : dNumOfItems (e :: l) = dNumOfItems l := by simp [dNumOfItems, hb]
      simp only [List.map_cons, List.sum_cons, hdcons, h1, Nat.one_mul, ih]
      omega
    · have hb : Nat.beq e.1 2 = true := nat_beq_true h2
      have hdcons : dNumOfItems (e :: l) = e.2.2.2 := by simp [dNumOfItems, hb]
      have hnot : ∀ e' ∈ l, e'.1 ≠ 2 := fun e' he' h2' =>
        hnd.1 (h2 ▸ h2' ▸ List.mem_map_of_mem he')
      have hd0 := dNumOfItems_zero_of_not_mem_two l hnot
      rw [hd0] at ih
      simp only [List.map_cons, List.sum_cons, hdcons, h2, ih]
      omega

lemma large_row_PQ_sum (t w : ℝ) (l : List (Nat × Nat × Nat × Nat))
    (hnd : (l.map (·.1)).Nodup) (hsub : ∀ e ∈ l, e.1 = 1 ∨ e.1 = 2) (ub : ℝ) :
    (l.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (e.1 * ub))).sum =
      (((l.map (·.2.2.2)).sum : Nat) - (dNumOfItems l : ℝ)) * chargeOf t w ub +
      (dNumOfItems l : ℝ) * chargeOf t w (2 * ub) := by
  induction l with
  | nil => simp [dNumOfItems]
  | cons e l ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have he := hsub e (by simp)
    have ih' := ih hnd.2 (fun e' he' => hsub e' (by simp [he']))
    rcases he with h1 | h2
    · have hb : Nat.beq e.1 2 = false := nat_beq_false (by omega)
      have hdcons : dNumOfItems (e :: l) = dNumOfItems l := by simp [dNumOfItems, hb]
      simp only [List.map_cons, List.sum_cons, hdcons, h1, Nat.cast_one, one_mul, Nat.cast_add]
      rw [ih']; ring
    · have hb : Nat.beq e.1 2 = true := nat_beq_true h2
      have hdcons : dNumOfItems (e :: l) = e.2.2.2 := by simp [dNumOfItems, hb]
      have hnot : ∀ e' ∈ l, e'.1 ≠ 2 := fun e' he' h2' =>
        hnd.1 (h2 ▸ h2' ▸ List.mem_map_of_mem he')
      have hd0 := dNumOfItems_zero_of_not_mem_two l hnot
      rw [hd0] at ih'
      simp only [List.map_cons, List.sum_cons, hdcons, h2, Nat.cast_ofNat, Nat.cast_add]
      rw [ih']; ring

theorem zL_eq_classSum (hinfo : AllRowsInfo) (t w : ℝ) {j : Nat} (hj2 : 2 ≤ j) (hj342 : j ≤ 342) :
    tbl.zL t w j =
      (((classRow j).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (e.1 * tbl.ub j))).sum) /
        (((classRow j).2.foldl (fun acc e => acc + e.1 * e.2.2.2) 0 : Nat) : ℝ) := by
  have hrok := (hinfo.rowOKAll j hj2 (by omega)).1
  obtain ⟨hD, hnd, hsumD, hall⟩ := rowOK_parts hrok
  obtain ⟨hsub, _⟩ := hinfo.largeSub j hj2 hj342
  set M := (classRow j).2.foldl (fun acc e => acc + e.1 * e.2.2.2) 0
  have hM : M = ((classRow j).2.map (·.2.2.2)).sum + dNumOfItems (classRow j).2 := by
    dsimp only [M]; rw [foldl_add_nat]; simpa using M_eq_add_dNum _ hnd hsub
  have hd_eq : tbl.d j = (dNumOfItems (classRow j).2 : ℝ) / (classRow j).1 := by
    change (if 2 ≤ j ∧ j ≤ 342 then lookup (classRow j).2 2 else 1) = _
    rw [ite_eq_left ⟨hj2, hj342⟩]
    exact lookup_two_eq_dNum_aux (classRow j).1 hD (classRow j).2 hnd hall
  have hM_real : (M : ℝ) = (classRow j).1 * (1 + tbl.d j) := by
    rw [hM, Nat.cast_add, hsumD, hd_eq]
    have hD0 : ((classRow j).1 : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp
  have h1d : 1 - tbl.d j =
      (((classRow j).1 : ℝ) - (dNumOfItems (classRow j).2 : ℝ)) / (classRow j).1 := by
    rw [hd_eq]
    have hD0 : ((classRow j).1 : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp
  have hnum : (((classRow j).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (e.1 * tbl.ub j))).sum) =
      (classRow j).1 * ((1 - tbl.d j) * tbl.r1 t w j + tbl.d j * tbl.r2 t w j) := by
    rw [large_row_PQ_sum t w (classRow j).2 hnd hsub (tbl.ub j), hsumD, h1d, hd_eq]
    have hD0 : ((classRow j).1 : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    unfold Table.r1 Table.r2
    field_simp
  unfold Table.zL
  rw [hnum, hM_real]
  have hD0 : ((classRow j).1 : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hdpos : 0 < 1 + tbl.d j := by have := tbl_WF.d_pos j; linarith
  field_simp

theorem zS_eq_classSum (hinfo : AllRowsInfo) (t w : ℝ) {j : Nat} (hj343 : 343 ≤ j) (hj903 : j ≤ 983) :
    tbl.zS t w j =
      (((classRow j).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (e.1 * tbl.ub j))).sum) /
        (((classRow j).2.foldl (fun acc e => acc + e.1 * e.2.2.2) 0 : Nat) : ℝ) := by
  have hrok := (hinfo.rowOKAll j (by omega) (by omega)).1
  obtain ⟨hD, hnd, _hsumD, _hall⟩ := rowOK_parts hrok
  have hnum : ∑ i ∈ tbl.stypes j, tbl.salpha j i * tbl.rS t w j i =
      (((classRow j).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (e.1 * tbl.ub j))).sum) / (classRow j).1 := by
    show ∑ i ∈ ((classRow j).2.map (·.1)).toFinset, lookup (classRow j).2 i * tbl.rS t w j i = _
    simp_rw [mul_comm (lookup _ _)]
    rw [sum_lookup_mul (fun i => tbl.rS t w j i) _ hnd]
    have hmap : ∀ l : List (Nat × Nat × Nat × Nat), (∀ e ∈ l, e ∈ (classRow j).2) →
        (l.map (fun e => tbl.rS t w j e.1 * q (e.2.1, e.2.2.1))).sum =
          (l.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (e.1 * tbl.ub j))).sum / (classRow j).1 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons, ih (fun e he => hl e (by simp [he]))]
        rw [row_share hrok (hl a (by simp))]
        unfold Table.rS
        simp only [List.map_cons, List.sum_cons]
        ring
    exact hmap _ (fun _ h => h)

  have hden : ∑ i ∈ tbl.stypes j, (i : ℝ) * tbl.salpha j i =
      (((classRow j).2.foldl (fun acc e => acc + e.1 * e.2.2.2) 0 : Nat) : ℝ) / (classRow j).1 := by
    show ∑ i ∈ (((classRow j).2.map (·.1)).toFinset : Finset ℕ), (i : ℝ) * lookup (classRow j).2 i = _
    rw [sum_lookup_mul (fun i : ℕ => (i : ℝ)) _ hnd, foldl_add_nat]
    have hmap : ∀ l : List (Nat × Nat × Nat × Nat), (∀ e ∈ l, e ∈ (classRow j).2) →
        (l.map (fun e => (e.1 : ℝ) * q (e.2.1, e.2.2.1))).sum =
          (((l.map (fun e => e.1 * e.2.2.2)).sum : ℕ) : ℝ) / (classRow j).1 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons, ih (fun e he => hl e (by simp [he]))]
        rw [row_share hrok (hl a (by simp))]
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
        ring
    have hm := hmap (classRow j).2 (fun _ h => h)
    simpa [Nat.zero_add] using hm
  unfold Table.zS
  rw [hnum, hden]
  have hD0 : ((classRow j).1 : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [div_div_div_cancel_right₀ hD0]

theorem tinySum_eq_classSum (hinfo : AllRowsInfo) (t w : ℝ) :
    ∑ i ∈ tbl.ttypes, tbl.talpha i * tbl.rT t w i =
      (((classRow 984).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (tbl.T e.1))).sum) / (classRow 984).1 := by
  have hrok := (hinfo.rowOKAll 984 (by omega) le_rfl).1
  obtain ⟨hD, hnd, -, -⟩ := rowOK_parts hrok
  show ∑ i ∈ ((classRow 984).2.map (·.1)).toFinset, lookup (classRow 984).2 i * tbl.rT t w i = _
  simp_rw [mul_comm (lookup _ _)]
  rw [sum_lookup_mul (fun i => tbl.rT t w i) _ hnd]
  have hmap : ∀ l : List (Nat × Nat × Nat × Nat), (∀ e ∈ l, e ∈ (classRow 984).2) →
      (l.map (fun e => tbl.rT t w e.1 * q (e.2.1, e.2.2.1))).sum =
        (l.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (tbl.T e.1))).sum / (classRow 984).1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih (fun e he => hl e (by simp [he]))]
      rw [row_share hrok (hl a (by simp))]
      unfold Table.rT
      simp only [List.map_cons, List.sum_cons]
      ring
  exact hmap _ (fun _ h => h)


end C94.Cert
