module
public import Patterns

@[expose] public section

namespace C94.Obstruction
open Classical C94.Cert C94.Temporal.Num C94.Temporal.Speed
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
attribute [local irreducible] propL bL resL records
def chosen (s : F) (h : 0 < val s ∧ val s ≤ 1) : Item := ⟨val s,h⟩
def fallback : Item := ⟨1,by norm_num,le_rfl⟩
def toItem (s : F) : Item :=
  if h : 0 < val s ∧ val s ≤ 1 then chosen s h else fallback
lemma toItem_eq {s : F} (h : 0 < val s ∧ val s ≤ 1) : (toItem s).size = val s := by
  simp only [toItem,dite_eq_left h]; rfl
def fruit (e : Tag) := toItem e.size
def Drop (τ : Table) (j : Nat) : Prop :=
  2 ≤ j ∧ j ≤ 983 ∧ ∃ x : Item, tbl.b j < x.size ∧ x.size ≤ tbl.ub j ∧ price τ x < money x
lemma goodTag {e : Tag} (h : tagOK e = true) :
    2 ≤ e.j ∧ e.j ≤ 983 ∧ (fruit e).size = val e.size ∧
    tbl.b e.j < (fruit e).size ∧ (fruit e).size ≤ tbl.ub e.j ∧ val e.lb ≤ money (fruit e) := by
  simp only [tagOK,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hl,hh⟩,lo⟩,hi⟩,h1⟩,h2⟩,hc⟩ := h
  rw [lt_val,val0] at lo
  rw [le_val,val1] at hi
  have he : (fruit e).size = val e.size := toItem_eq ⟨lo,hi⟩
  refine ⟨hl,hh,he,?_,?_,?_⟩
  · rw [he,←edge_val];exact lt_val.mp h1
  · rw [he,Table.ub,←edge_val];exact le_val.mp h2
  · split at hc
    · rename_i hm
      rw [Bool.and_eq_true] at hc
      exact med _ hl hm _ _ _ he (by simp only [Bool.and_eq_true,h1,h2,hc.1,hc.2,and_self])
    · rename_i hm
      exact little _ (not_le.mp hm) hh _ _ _ he (by simp only [Bool.and_eq_true,h1,h2,hc,and_self])
lemma row_values (τ : Table) {l : Pattern} (hv : l.all tagOK = true)
    (hn : ∀ e ∈ l, ¬ Drop τ e.j) :
    load (l.map fruit) = val (sumF Tag.size l) ∧
    val (sumF Tag.lb l) ≤ weightOf (price τ) (l.map fruit) := by
  induction l with
  | nil => simp only [List.map_nil,load_nil,sumF,val0,weightOf,List.sum_nil,le_refl,and_self]
  | cons a l ih =>
    rw [List.all_cons,Bool.and_eq_true] at hv
    obtain ⟨hlo,hhi,he,hb,hu,hm⟩ := goodTag hv.1
    obtain ⟨hs,hw⟩ := ih hv.2 (fun e h => hn e (List.mem_cons_of_mem a h))
    have ha : money (fruit a) ≤ price τ (fruit a) := by
      by_contra! h
      exact hn a List.mem_cons_self ⟨hlo,hhi,fruit a,hb,hu,h⟩
    rw [List.map_cons,load_cons,hs,he,sumF,plus_val,weight_cons,sumF,plus_val]
    exact ⟨rfl,add_le_add (hm.trans ha) hw⟩
lemma one_hit {τ : Table} (hτ : τ.WF) {r : F} (ht : (v4 τ hτ).asymptoticRatio ≤ (val r:EReal))
    {l : Pattern} (hv : rowOK' r l = true) : ∃ e ∈ l, Drop τ e.j := by
  by_contra! hn
  simp only [rowOK',Bool.and_eq_true,le_val,lt_val,plus_val,val1] at hv
  obtain ⟨hs,hw⟩ := row_values τ hv.2 hn
  let x := toItem bigF
  have hx : x.size = val bigF := toItem_eq (by norm_num [bigF,val])
  have hh : 1/2 < x.size := by rw [hx];norm_num [val,bigF]
  have hp : price τ x = 1 := by
    rw [price,wt,ite_eq_left hh]
    change chargeOf (1/2) 1 x.size = 1
    rw [indicator,ite_eq_left hh]
  let B := x :: l.map fruit
  have hb : load B ≤ 1 := by rw [show B = _ from (rfl : B = x :: l.map fruit),load_cons,hx,hs];exact hv.1.1
  have hn' : 0 < load B := by
    unfold B
    rw [load_cons]
    exact add_pos_of_pos_of_nonneg x.pos (load_nonneg _)
  have hg : val r < weightOf (price τ) B := by
    unfold B
    rw [weight_cons,hp]
    exact hv.1.2.trans_le (add_le_add le_rfl hw)
  have he := necessary_ratio τ hτ B hb hn' ((val_nn r).trans hg.le)
  exact (not_lt.mpr (he.trans ht)) (EReal.coe_lt_coe_iff.mpr hg)
def many (τ : Table) (n : Nat) :=
  ∃ ids : List Nat, ids.Nodup ∧ ids.length = n ∧ ∀ j ∈ ids, Drop τ j
lemma hits {τ : Table} (hτ : τ.WF) {r : F} (ht : (v4 τ hτ).asymptoticRatio ≤ (val r:EReal))
    {ls : List Pattern} (hs : separated ls = true) (hv : ls.all (rowOK' r) = true) :
    ∃ ids : List Nat, ids.Nodup ∧ ids.length = ls.length ∧
      ∀ j ∈ ids, Drop τ j ∧ ∃ l ∈ ls, ∃ e ∈ l, e.j = j := by
  induction ls with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    rw [separated,Bool.and_eq_true] at hs
    rw [List.all_cons,Bool.and_eq_true] at hv
    obtain ⟨e,he,hd⟩ := one_hit hτ ht hv.1
    obtain ⟨ids,hnd,hlen,hm⟩ := ih hs.2 hv.2
    refine ⟨e.j::ids,List.nodup_cons.mpr ⟨?_,hnd⟩,by simp [hlen],?_⟩
    · intro hx
      obtain ⟨b,hb,f,hf,heq⟩ := (hm _ hx).2
      have hsep := List.all_eq_true.mp hs.1 b hb
      have hdiff := List.all_eq_true.mp (List.all_eq_true.mp hsep e he) f hf
      simp [heq] at hdiff
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hr
      · exact ⟨hd,a,List.mem_cons_self,e,he,rfl⟩
      obtain ⟨hh,b,hb,f,hf,heq⟩ := hm j hr
      exact ⟨hh,b,List.mem_cons_of_mem _ hb,f,hf,heq⟩
theorem many_hits {τ : Table} (hτ : τ.WF) {r : F} (ht : (v4 τ hτ).asymptoticRatio ≤ (val r:EReal))
    {ls : List Pattern} (hs : separated ls = true) (hv : ls.all (rowOK' r) = true) :
    many τ ls.length := by
  obtain ⟨ids,hnd,hl,hm⟩ := hits hτ ht hs hv
  exact ⟨ids,hnd,hl,fun j hj => (hm j hj).1⟩
end
end C94.Obstruction
