module
public import Classes

@[expose] public section

namespace WU6
open C94 Classical C94.Cert C94.Temporal C94.Temporal.Num
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
attribute [local irreducible] propL bL resL records
variable {t : ℝ} {r : RowParams} {x : Item}
lemma smallBound (hx : accepts false x) (hv : RowValid tbl t r)
    (a : Menu.Choice t r) (hg : Guard t r a) :
    smallFloor t r.w ≤ Menu.W a x := by
  obtain ⟨h1,h2⟩ := smallClass hx
  have ub := constants.2.2.2.2
  cases a with
  | none =>
    change _ ≤ C94.wt tbl t r x
    rw [tbl_WF.wt_small t r (j:=582) (by decide) (by decide) (by decide) h1 h2]
    unfold Table.zS
    rw [smallRow]
    norm_num [Table.rS,chargeOf,ub,smallFloor]
    split_ifs <;> linarith [hv.w0,hv.w1]
  | some G =>
    have ht : 31/100 ≤ t := by
      by_contra! h
      have hfalse := hg.atLo h
      contradiction
    let D := G.plan tbl tbl_WF
    change _ ≤ C94.Temporal.wt tbl D x
    rw [C94.Temporal.wt_small tbl_WF D (j:=582) (by decide) (by decide) (by decide) h1 h2]
    unfold C94.Temporal.zS
    rw [smallRow]
    have h2' : 0 ≤ rS tbl D 582 2 := bill_nn D
    have h3' : 0 ≤ rS tbl D 582 3 := bill_nn D
    have h6 : rS tbl D 582 6 = 1 := by
      unfold rS bill
      rw [ub,ite_eq_left (by norm_num)]
      exact D.lone _ (by norm_num) (by push_cast;linarith)
    rw [h6,smallFloor,ite_eq_right (by linarith),ite_eq_right (by linarith)]
    linarith only [h2',h3']

lemma hugePrice (hv : RowValid tbl t r) (a : Menu.Choice t r) (hg : Guard t r a)
    (z : Bundle) :
    (0 ≤ Menu.W a (fake z) ∧ Menu.W a (fake z) ≤ 1) ∧
    (t < 31/100 → (fake z).size < 1-t → Menu.W a (fake z) = r.w) := by
  have hh : 1/2 < (fake z).size := by cases z <;> norm_num [fake,size,reserve,Item.size]
  constructor
  · cases a with
    | none =>
      change 0 ≤ C94.wt tbl t r _ ∧ C94.wt tbl t r _ ≤ 1
      rw [C94.wt,ite_eq_left hh,chargeOf,ite_eq_left hh]
      split <;> constructor <;> linarith [hv.w0,hv.w1]
    | some G =>
      let D := G.plan tbl tbl_WF
      change 0 ≤ C94.Temporal.wt tbl D _ ∧ C94.Temporal.wt tbl D _ ≤ 1
      rw [C94.Temporal.wt,ite_eq_left hh]
      exact ⟨bill_nn D,bill_le D⟩
  · intro ht hs
    rw [hg.atLo ht]
    change C94.wt tbl t r _ = _
    rw [C94.wt,ite_eq_left hh,chargeOf,ite_eq_left hh,ite_eq_right (not_le.mpr hs)]

lemma arithmetic (w p q u v : ℝ)
    (hw : 0 ≤ w) (h1 : 19/400 ≤ t → t < 11/80 → 3193/10000 ≤ w)
    (h2 : 11/80 ≤ t → t < 19/80 → 259/1000 ≤ w)
    (h3 : 19/80 ≤ t → t < 23/80 → 49/100 ≤ w)
    (h4 : 23/80 ≤ t → t < 1/3 → 77/100 ≤ w)
    (hp : p ≤ 1) (hq : q ≤ 1) (hu : u ≤ 1) (hv : v ≤ 1)
    (ep : t < 19/80 → p = w) (eq : t < 19/80 → q = w)
    (eu : t < 19/100 → u = w) (ev : t < 19/400 → v = w) :
    gain + (6*p + 2*q + 8*u + 29*v) ≤ 84 * (bigFloor t w + smallFloor t w) := by
  unfold gain bigFloor smallFloor
  rcases lt_or_ge t (1/3) with ht|ht
  · rw [ite_eq_left ht]
    rcases lt_or_ge t (23/80) with ha|ha
    · rw [ite_eq_left ha]
      rcases lt_or_ge t (11/80) with hb|hb
      · rw [ite_eq_left hb,ep (by linarith),eq (by linarith),eu (by linarith)]
        rcases lt_or_ge t (19/400) with hc|hc
        · rw [ev hc];linarith
        · linarith [h1 hc hb]
      · rw [ite_eq_right (not_lt.mpr hb)]
        rcases lt_or_ge t (19/80) with hc|hc
        · rw [ep hc,eq hc]
          rcases lt_or_ge t (19/100) with hd|hd
          · rw [eu hd];linarith [h2 hb hc]
          · linarith [h2 hb hc]
        · linarith [h3 hc ha]
    · rw [ite_eq_right (not_lt.mpr ha),ite_eq_right (by linarith)]
      linarith [h4 ha ht]
  · rw [ite_eq_right (not_lt.mpr ht),ite_eq_right (by linarith),ite_eq_right (by linarith)]
    linarith

theorem charge_cycle (hv : RowValid tbl t r) (a : Menu.Choice t r) (hg : Guard t r a) :
    Enough (Menu.W a) (floorFn t r.w) := by
  have H := hugePrice hv a hg
  refine ⟨?_,?_,fun z => (H z).1,?_⟩
  · intro b
    unfold floorFn bigFloor smallFloor
    split_ifs <;> linarith [hv.w0]
  · intro b x hx
    cases b
    · exact smallBound hx hv a hg
    · exact bigBound hx hv a hg
  · apply arithmetic _ _ _ _ _ hv.w0 hg.w1 hg.w2 hg.w3 hg.w4
      (H .p).1.2 (H .q).1.2 (H .u).1.2 (H .v).1.2
    all_goals
      intro ht
      apply (H _).2 (by linarith)
      norm_num [fake,Item.size,size,reserve]; linarith

end
end WU6
