module
public import Meaning

@[expose] public section

namespace C94.Temporal.Speed
open C94.Cert Num Reduced Eval
set_option autoImplicit false
set_option maxHeartbeats 2500000
attribute [local irreducible] propL bL resL records
lemma dollars {n d D a : Nat} {s : F} (hd : 0 < d)
    (h : scale*n*(s.2+1) - D*s.1*d ≤ a*(s.2+1)*d) :
    profit D (val s,(raw (n,d):ℝ)) ≤ a := by
  rw [Nat.sub_le_iff_le_add] at h
  have h' : (scale:ℝ)*n*(s.2+1) ≤ (a:ℝ)*(s.2+1)*d+D*s.1*d := by exact_mod_cast h
  simp only [profit,raw_eq,q,val]
  field_simp
  linarith only [h']
lemma dom {n d : Nat} {b : Bound} {s : F} (hd : 0 < d)
    (h : coversN b s (scale*n*(s.2+1)) d = true) :
    fits b (val s,(raw (n,d):ℝ)) := by
  refine ⟨val_nn _,?_⟩
  simp only [coversN,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,List.any_eq_true] at h
  rcases h with hz|⟨e,he,hv,hs⟩
  · left
    have hr := dollars (s:=s) (n:=n) (D:=b.density) (a:=0) hd (by simp [hz])
    simpa only [Nat.cast_zero] using hr
  · right
    refine ⟨e,he,?_,dollars hd hv⟩
    change (e.1:ℝ) / e.2.1 ≤ val s
    by_cases hz : e.2.1 = 0
    · simpa only [hz,Nat.cast_zero,div_zero] using val_nn s
    unfold val
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm (s.1:ℝ)]
    exact_mod_cast hs
lemma chk_spec {s y : F} {b : Bound} (h : chk b s y = true) : fits b (val s,val y) := by
  have h' := dom (b:=b) (n:=y.1) (s:=s) (Nat.succ_pos y.2) h
  simpa only [raw_eq,q,Nat.cast_add,Nat.cast_one,val,Nat.cast_succ] using h'
lemma sub_spec {x y : F} (h : le y x = true) : val (subF x y) = val x - val y := by
  rw [Num.le,Nat.ble_eq] at h
  have hp : 1 ≤ (x.2+1)*(y.2+1) := Nat.succ_le_of_lt (by positivity)
  unfold val subF
  simp only [←Nat.cast_one (R:=ℝ),←Nat.cast_add,Nat.sub_add_cancel hp,Nat.cast_sub h]
  push_cast
  field_simp
lemma div_spec (x y : F) : val (divF x y) = val x / val y := by
  rw [divF,raw_val]
  simp only [q,val,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring
lemma hg_spec {p : Record} {b : Parcel} (hv : Valid p) (hh : hg p b = true)
    (z : Proxy) (hz : z ∈ Menu.huge (which p hv)) : fits b.whole z := by
  rw [hg,Bool.and_eq_true] at hh
  rw [Menu.huge.eq_def,Finset.mem_insert] at hz
  rcases hz with rfl|hz
  · have h := chk_spec hh.1
    rw [valH] at h
    exact h
  · unfold which at hz
    by_cases ho : p.active = true
    · rw [dite_eq_left ho] at hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨r,hr,rfl⟩ := grid_out a ha
      rw [←tab_spec] at hr
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hr
      have hx := hh.2
      rw [ite_eq_left ho] at hx
      have hb := List.all_eq_true.mp hx m hm
      rw [Bool.and_eq_true] at hb
      have he := chk_spec hb.2
      rw [sub_spec hb.1,val1,plus_val] at he
      simp only [embed,fm,rat_eq]
      exact he
    · rw [dite_eq_right ho] at hz
      exact (Finset.notMem_empty _ hz).elim
end C94.Temporal.Speed
