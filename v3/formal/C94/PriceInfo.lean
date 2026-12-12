-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.PriceAux

@[expose] public section
namespace C94.Cert
set_option Elab.async false
set_option maxRecDepth 200000
open Classical Finset

theorem checkAllRowsOK_spec (h : checkAllRowsOK = true) : AllRowsInfo := by
  unfold checkAllRowsOK at h
  simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hbLen, hbUnit⟩, hbAnti⟩, hresLen⟩, hresUnit⟩, haux⟩
  rcases hbL : bL with _ | ⟨b0, _ | ⟨b1, bRest⟩⟩
  · rw [hbL] at hbLen; simp at hbLen
  · rw [hbL] at hbLen; simp at hbLen
  · rw [hbL] at haux
    have hbPos : ∀ p ∈ bL, 0 < p.2 ∧ 0 < p.1 ∧ p.1 ≤ p.2 := by
      intro p hp
      have hu := hbUnit p hp
      unfold checkUnitFrac at hu
      simp only [Bool.and_eq_true, Nat.blt, Nat.ble_eq] at hu
      omega
    have hresPos : ∀ p ∈ resL, 0 < p.2 ∧ 0 < p.1 ∧ p.1 ≤ p.2 := by
      intro p hp
      have hu := hresUnit p hp
      unfold checkUnitFrac at hu
      simp only [Bool.and_eq_true, Nat.blt, Nat.ble_eq] at hu
      omega
    have hlenRest : 2 + bRest.length = 984 := by rw [hbL] at hbLen; simp at hbLen; omega
    dsimp only at haux
    obtain ⟨hkeys, hprop⟩ := checkAllRowsAux_spec bRest b1 2 propL haux le_rfl hlenRest
      (by simp [hbL])
      (fun r hr => by
        rw [hbL, show 2 + r = r + 1 + 1 by omega]
        simp [List.getD_eq_getElem?_getD])
    have hnd : (propL.map (·.1)).Nodup := by rw [hkeys]; exact List.nodup_range'
    have hclass : ∀ j, 2 ≤ j → j ≤ 984 →
        ∃ D items, (j, D, items) ∈ propL ∧ classRow j = (D, items) := by
      intro j hj2 hj904
      have hjmem : j ∈ propL.map (·.1) := by rw [hkeys]; exact List.mem_range'_1.2 ⟨hj2, by omega⟩
      obtain ⟨⟨jg, D, items⟩, hm, hjg⟩ := List.mem_map.1 hjmem
      dsimp only at hjg
      subst hjg
      refine ⟨D, items, hm, ?_⟩
      unfold classRow
      rw [find_eq_of_mem_nodup (·.1) propL (jg, D, items) hm hnd]
      simp
    refine ⟨hbLen, hbAnti, hbPos, hresLen, hresPos, hkeys, ?_, ?_, ?_, ?_⟩
    · intro j hj2 hj904
      obtain ⟨D, items, hm, hcr⟩ := hclass j hj2 hj904
      obtain ⟨h1, h2, _⟩ := hprop j D items hm
      rw [hcr]; exact ⟨h1, h2⟩
    · intro j hj2 hj903 e he
      obtain ⟨D, items, hm, hcr⟩ := hclass j hj2 (by omega)
      rw [hcr] at he
      exact ((hprop j D items hm).2.2.2 hj903).2.1 e he
    · intro j hj2 hj342
      obtain ⟨D, items, hm, hcr⟩ := hclass j hj2 (by omega)
      rw [hcr]
      exact ((hprop j D items hm).2.2.2 (by omega)).2.2 hj342
    · intro e he
      obtain ⟨D, items, hm, hcr⟩ := hclass 984 (by omega) le_rfl
      rw [hcr] at he
      exact (hprop 984 D items hm).2.2.1 rfl e he


end C94.Cert
