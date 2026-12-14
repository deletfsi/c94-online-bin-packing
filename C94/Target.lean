module
-- Exact partition and formal interface to the outstanding numerical inequalities.
public import C94.CutCheck

@[expose] public section

namespace C94.Temporal.Num
open Classical Finset C94.Cert
noncomputable section
set_option maxHeartbeats 1000000
attribute [local irreducible] propL bL resL records

-- List indexing lemmas adapted from CertTable (Apache-2.0).
private lemma getElem_drop_add {α : Type*} (l : List α) (d i k : Nat)
    (h1 : i < (l.drop d).length) (h2 : k < l.length) (hk : d + i = k) :
    (l.drop d)[i] = l[k] := by
  subst hk; rw [List.getElem_drop]

private lemma getElem_drop_take_add {α : Type*} (l : List α) (d n i k : Nat)
    (h1 : i < ((l.drop d).take n).length) (h2 : k < l.length) (hk : d + i = k) :
    ((l.drop d).take n)[i] = l[k] := by
  subst hk; rw [List.getElem_take, List.getElem_drop]


theorem bnds_ok : checkBnds = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range'_1.mp hj
  have hb := hB.2.2.1
  have hh : bL.getD j (0,1) ∈ bL.drop 1 := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.mem_iff_getElem.mpr ⟨j-1,by simp [hb];omega, getElem_drop_add bL 1 (j-1) j
          (by simp [hb];omega) (by omega) (by omega)⟩
  exact List.all_eq_true.mp bnds_check _ hh

theorem pa_ok : checkPa = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range'_1.mp hj
  have hb := hB.2.2.1
  have hh : bL.getD (j-1) (0,1) ∈ (bL.drop 1).take 341 := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.mem_iff_getElem.mpr ⟨j-2,by simp [hb];omega, getElem_drop_take_add bL 1 341 (j-2) (j-1)
          (by simp [hb];omega) (by omega) (by omega)⟩
  exact List.all_eq_true.mp pair_check _ hh

theorem sm_ok : checkSm = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have h := List.mem_range'_1.mp hj
  have hpLen := hpropKeys.1
  have hbLen := hB.2.2.1
  have hIdx : j-343 < (((propL.drop 341).take 641).zip (bL.drop 342)).length := by
    simp [hpLen,hbLen];omega
  have hs := List.all_eq_true.mp sm_check _ (List.getElem_mem hIdx)
  rw [List.getElem_zip] at hs
  have hp_eq : (((propL.drop 341).take 641)[j - 343]'(by simp [hpLen]; omega)).2 = classRow j := by
    have hidx := getElem_drop_take_add propL 341 641 (j - 343) (j - 2)
      (by simp [hpLen]; omega) (by rw [hpLen]; omega) (by omega)
    rw [hidx, classRow_eq_getElem (by omega) (by omega)]
  have hb_eq : (bL.drop 342)[j - 343]'(by simp [hbLen]; omega) = bL.getD (j - 1) (0, 1) := by
    have hidx := getElem_drop_add bL 342 (j - 343) (j - 1)
      (by simp [hbLen]; omega) (by rw [hbLen]; omega) (by omega)
    rw [hidx, List.getD_eq_getElem _ _ (by rw [hbLen]; omega)]
  rw [hp_eq, hb_eq] at hs
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (show i ∈ (classRow j).2.map (·.1) from hi)
  exact List.all_eq_true.mp hs e he

theorem linked : Chain 0 (records.flat.map Record.row) := by
  have h := Tree.chain records_ok (rest := []) (by change val (1,1) = 1/2; exact valH)
  simpa only [List.append_nil,val0] using h

lemma Tree.has_mem {a : Tree} {z : F} (h : a.has z = true) :
    ∃ p ∈ a.flat, val z = p.row.y := by
  induction a with
  | nil => simp [Tree.has] at h
  | node l p r il ir =>
    rw [Tree.has] at h
    split at h
    · rename_i he; exact ⟨p, by simp [Tree.flat],eq_val.mp he⟩
    · split at h
      · obtain ⟨u,hu,he⟩ := il h
        exact ⟨u,by simp [Tree.flat,hu],he⟩
      · obtain ⟨u,hu,he⟩ := ir h
        exact ⟨u,by simp [Tree.flat,hu],he⟩

def Increasing (rs : List RowParams) : Prop := ∀ r ∈ rs, r.x < r.y
lemma first_le {rs : List RowParams} {x : ℝ} (h : Chain x rs) (hinc : Increasing rs)
    {r : RowParams} (hr : r ∈ rs) : x ≤ r.x := by
  induction rs generalizing x with
  | nil => simp at hr
  | cons p rs ih =>
    obtain ⟨he,hc⟩ := h
    have hp := hinc p (List.mem_cons_self)
    rcases List.mem_cons.mp hr with hr|hr
    · rw [hr,he]
    · have := ih hc (fun _ hi => hinc _ (List.mem_cons_of_mem p hi)) hr
      linarith

lemma disjoint {rs : List RowParams} {x : ℝ} (h : Chain x rs) (hinc : Increasing rs)
    {p r : RowParams} (hp : p ∈ rs) (hr : r ∈ rs) : Outside r p.y := by
  induction rs generalizing x with
  | nil => simp at hr
  | cons a rs ih =>
    obtain ⟨he,hc⟩ := h
    have hi : Increasing rs := fun _ h => hinc _ (List.mem_cons_of_mem a h)
    rcases List.mem_cons.mp hp with hp|hp <;> rcases List.mem_cons.mp hr with hr|hr
    · rw [hp,hr]; exact Or.inr le_rfl
    · rw [hp]; exact Or.inl (first_le hc hi hr)
    · rw [hr]; exact Or.inr ((first_le hc hi hp).trans (hi p hp).le)
    · exact ih hc hi hp hr

theorem increasing : Increasing (records.flat.map Record.row) := by
  intro r hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  exact (Tree.all_valid records_ok p hp).lt

variable {r : RowParams} (hr : r ∈ records.flat.map Record.row)
include hr
lemma outside {z : F} (hz : point z = true) : Outside r (val z) := by
  simp only [point,Bool.or_eq_true,Nat.beq_eq] at hz
  rcases hz with hz|hz
  · have h : val z = 0 := by simp [val,hz]
    rw [h]; exact Or.inl (first_le linked increasing hr)
  · obtain ⟨p,hp,he⟩ := Tree.has_mem hz
    rw [he]
    exact disjoint linked increasing (List.mem_map.mpr ⟨p,hp,rfl⟩) hr

lemma outside_cut {z : F} (hz : test z = true) : Cut r (val z) := by
  unfold Cut
  simp only [test,Bool.and_eq_true] at hz
  obtain ⟨h1,h2⟩ := hz
  split at h2
  · rename_i hh
    have hv := le_val.mp hh
    rw [valH] at hv
    rw [min_eq_left (by linarith)]
    exact outside hr h2
  · rename_i hh
    have hv := mt le_val.mpr hh
    rw [valH] at hv
    have hn : z.1 ≤ z.2+1 := by simpa [le] using h1
    have he : val (z.2+1-z.1,z.2) = 1-val z := by
      unfold val
      dsimp only
      rw [Nat.cast_sub hn,Nat.cast_add,Nat.cast_one]
      field_simp
    rw [min_eq_right (by linarith),←he]
    exact outside hr h2

theorem breaks_verified : Breaks r where
  b j hj hl := by
    have hm : j ≤ 983 := hl
    have h := List.all_eq_true.mp bnds_ok j (List.mem_range'_1.mpr ⟨hj,by omega⟩)
    simpa only [edge_val] using outside hr h
  pair j hj hl := by
    have hm : j ≤ 342 := hl
    have h := List.all_eq_true.mp pa_ok j (List.mem_range'_1.mpr ⟨hj,by omega⟩)
    simpa only [small,times_val,val2,edge_val,Table.ub] using outside_cut hr h
  small j hj hl i hi := by
    have hm : j ≤ 983 := hl
    have hn : 342 < j := hj
    have hj' := List.all_eq_true.mp sm_ok j (List.mem_range'_1.mpr ⟨hn,by omega⟩)
    have hi' : i ∈ keys j := List.mem_toFinset.mp hi
    have h := List.all_eq_true.mp hj' i hi'
    have he : val (i,0) = i := by simp [val]
    simpa only [small,times_val,he,edge_val,Table.ub] using outside_cut hr h
  tiny i hi := by
    have hi' : i ∈ keys 984 := List.mem_toFinset.mp hi
    have h := List.all_eq_true.mp tiny_check i hi'
    change Cut r (q (resL.getD (i-1) (0,1)))
    simpa only [tiny,raw_val] using outside_cut hr h
omit hr

def Rstar : ℝ :=
  44677153571571318907924235383492044799939689199903070183650490487960407143749955659 /
  28466666666666638751138888888892552636111111111539073888888888834524000000000000000

theorem outward : Rstar < (1569455043498 : ℝ)/1000000000000 ∧
    (1569455043498 : ℝ)/1000000000000 < 157/100 := by norm_num [Rstar]

/-- Explicit open proof obligation. Only the two proxy optimization inequalities
remain for each member of the concrete table. -/
def Knapsacks : Prop :=
  ∀ p, ∀ hp : p ∈ records.flat,
    let a := which p (Tree.all_valid records_ok p hp)
    Knap (Menu.whole a) 1 (Menu.density a) 0 Rstar ∧
    Knap (Menu.gap a) p.row.y (Menu.density a) 1 Rstar

theorem conditional_result (hk : Knapsacks) :
    (∀ I, IsPacking I (c94.packing I)) ∧ c94.AdditiveBound Rstar 12350 ∧
      Constant94a.C94 ≤ (Rstar : EReal) := by
  apply finite_reduction _ _ linked
  intro r hr
  have hcut := breaks_verified hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have hv := Tree.all_valid records_ok p hp
  exact ⟨hv.lt,hv.high,hcut,hv.valid,which p hv,chosen_open p hv,hk p hp⟩
end
end C94.Temporal.Num
