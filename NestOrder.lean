module
-- WU. The earlier blocked permutation admits n pairs for the outer machine.
public import NestBound
public import LowerG

@[expose] public section

namespace WUChannel.Slots
open Classical C94 C94.Cert C94.Six C94.Temporal.Reduced
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

lemma HA (n : ℕ) : Pairs n (WU6.copiesOf [x1,x582] n) := by
  unfold WU6.copiesOf
  induction n with
  | zero => exact Pairs.nil
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons]
    exact Pairs.next (by norm_num [H,Item.size,x1])
      (by norm_num [A,WU6.accepts,x582,Item.size,WU6.size,WU6.units]) ih

theorem recovered (hc : Coverage packets) (n : ℕ) :
    (alg.cost (WU6.Blocked.bad n):ℝ) ≤ (1543005000001:ℝ)/1000000000000 * n + 7966 := by
  have hs : [x1,x582].Sublist WU6.Blocked.short :=
    ((List.nil_sublist [x870,x865,x846]).cons_cons _).cons_cons _
  have h : (WU6.copiesOf [x1,x582] n).Sublist (WU6.Blocked.bad n) :=
    (WU6.repeat_sub hs n).trans (List.sublist_append_left _ _)
  have hh := (huge_targets hc (HA n) h).2.2 (WU6.Blocked.best n).le
  rw [WU6.Blocked.best] at hh
  exact hh

theorem all_three (hc : Coverage packets) {I : List Item} {n : ℕ}
    (ho : WU6.three x1 WU6.tail6 n I) :
    (alg.cost I:ℝ) ≤ (1554522242668:ℝ)/1000000000000 * n + 7967 := by
  have hn := (WU6.new_three hc ho).1
  have hp : Mixed n (WU6.copiesOf [x342,x582] n) := by
    clear hn ho
    unfold WU6.copiesOf
    induction n with
    | zero => exact Mixed.nil
    | succ n ih =>
      rw [List.replicate_succ,List.flatten_cons]
      exact Mixed.next (Or.inr (by norm_num [L,WU6.accepts,x342,Item.size,WU6.size,WU6.units]))
        (by norm_num [A,WU6.accepts,x582,Item.size,WU6.size,WU6.units]) ih
  have hs : [x342,x582].Sublist WU6.tail6 :=
    ((List.nil_sublist [x870,x865,x846]).cons_cons _).cons_cons _
  have hs' : (WU6.copiesOf [x342,x582] n).Sublist I := by
    rcases ho with rfl|rfl|rfl
    · exact WU6.repeat_sub (hs.cons x1) n
    · exact (WU6.repeat_sub hs n).trans (List.sublist_append_right _ _)
    · exact (WU6.repeat_sub hs n).trans (List.sublist_append_left _ _)
  have ht := (mixed_targets hc hp hs').2.1 hn.le
  rw [hn] at ht
  exact ht

end
end WUChannel.Slots
