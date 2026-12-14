module
public import Change
public import Samples55
public import Samples56

@[expose] public section

namespace C94.Obstruction
open Classical C94.Cert C94.Temporal.Num
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
attribute [local irreducible] propL bL resL records
structure SameGrid (τ : Table) : Prop where
  b : τ.b = tbl.b
  M : τ.M = tbl.M
  L : τ.L = tbl.L
def Changed (τ : Table) (j : Nat) : Prop :=
  if j ≤ 342 then τ.d j ≠ tbl.d j
  else τ.stypes j ≠ tbl.stypes j ∨ ∃ i ∈ tbl.stypes j, τ.salpha j i ≠ tbl.salpha j i
def manyChanges (τ : Table) (n : Nat) : Prop :=
  ∃ ids : List Nat, ids.Nodup ∧ ids.length = n ∧
     ∀ j ∈ ids, 2 ≤ j ∧ j ≤ 983 ∧ Changed τ j
lemma drop_implies_change {τ : Table} (hτ : τ.WF) (hg : SameGrid τ) {j : Nat}
    (hd : Drop τ j) : Changed τ j := by
  obtain ⟨h2,hm,x,hl,hu,hx⟩ := hd
  have hu' : x.size ≤ τ.ub j := by rw [Table.ub,hg.b];exact hu
  have hl' : τ.b j < x.size := hg.b.symm ▸ hl
  have hm' : j ≤ τ.M := by rw [hg.M];exact hm
  unfold Changed
  split
  · rename_i hs
    intro he
    have hj : j ≤ τ.L := by rw [hg.L];exact hs
    rw [price,money,hτ.wt_large _ _ h2 hj hl' hu',tbl_WF.wt_large _ _ h2 hs hl hu] at hx
    simp only [rp,reduceCtorEq,ite_false,Table.IsThr,Table.zL,Table.r1,Table.r2,Table.ub,
      hg.L,hg.b,he] at hx
    exact lt_irrefl _ hx
  · rename_i hs
    by_contra! he
    have hf : tbl.L < j := not_le.mp hs
    have h' : τ.L < j := by rw [hg.L];exact hf
    rw [price,money,hτ.wt_small _ _ h2 h' hm' hl' hu',tbl_WF.wt_small _ _ h2 hf hm hl hu] at hx
    apply (ne_of_lt hx)
    unfold Table.zS
    rw [he.1]
    congr 1
    · exact Finset.sum_congr rfl (fun i hi => by rw [he.2 i hi,Table.rS,Table.rS,Table.ub,Table.ub,hg.b])
    · exact Finset.sum_congr rfl (fun i hi => by rw [he.2 i hi])
theorem quota_changes {τ : Table} (hτ : τ.WF) (hg : SameGrid τ) {n : Nat}
    (hm : many τ n) : manyChanges τ n := by
  obtain ⟨ids,hd,hl,hs⟩ := hm
  exact ⟨ids,hd,hl,fun j hj => ⟨(hs j hj).1,(hs j hj).2.1,drop_implies_change hτ hg (hs j hj)⟩⟩
theorem need156 {τ : Table} (hτ : τ.WF)
    (hr : (v4 τ hτ).asymptoticRatio ≤ ((1.56:ℝ):EReal)) : many τ 146 := by
  rw [←count56]
  apply many_hits hτ _ sep56 pass56
  rw [show val (39,24) = 1.56 by norm_num [val]]
  exact hr
theorem need155 {τ : Table} (hτ : τ.WF)
    (hr : (v4 τ hτ).asymptoticRatio ≤ ((1.55:ℝ):EReal)) : many τ 185 := by
  rw [←count55]
  apply many_hits hτ _ sep55 pass55
  rw [show val (31,19) = 1.55 by norm_num [val]]
  exact hr
theorem change156 {τ : Table} (hτ : τ.WF) (hg : SameGrid τ)
    (hr : (v4 τ hτ).asymptoticRatio ≤ ((1.56:ℝ):EReal)) : manyChanges τ 146 :=
  quota_changes hτ hg (need156 hτ hr)
theorem change155 {τ : Table} (hτ : τ.WF) (hg : SameGrid τ)
    (hr : (v4 τ hτ).asymptoticRatio ≤ ((1.55:ℝ):EReal)) : manyChanges τ 185 :=
  quota_changes hτ hg (need155 hτ hr)
end
end C94.Obstruction
