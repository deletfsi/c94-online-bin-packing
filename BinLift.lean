module
-- WU. Lift placement of a reserved item to placements of its real contents.
public import C94.Defs

@[expose] public section

namespace WU6
open C94 Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

abbrev Bins := List (List Item)
abbrev Cell := List Item × List Item
abbrev Book := List Cell
def virtual (D : Book) : Bins := D.map Prod.fst
def physical (D : Book) : Bins := D.map Prod.snd
def room (b : Cell) := load b.1 - load b.2
def Space (D : Book) (r : ℝ) : Prop :=
  (∀ b ∈ D, 0 ≤ room b) ∧ (0 < r → ∃ b ∈ D, r ≤ room b)
def Rel (P : Bins) (D : Book) (r : ℝ) := P.Perm (virtual D) ∧ Space D r

lemma place {x y : Item} {P Q : Bins} {D : Book} {r s : ℝ}
    (h : Rel P D r) (hc : NoReloc P Q y)
    (hd : s ≤ y.size - x.size ∨ (s ≤ r ∧ x.size ≤ y.size)) (hxy : x.size ≤ y.size) :
    ∃ E, Rel Q E s ∧ NoReloc (physical D) (physical E) x := by
  rcases h with ⟨hp,ha,hb⟩
  rcases hc with hc|⟨l,B,u,B',he,hq,hb'⟩
  · refine ⟨([y],[x])::D, ⟨hc.trans ((hp.append_right _).trans List.perm_append_comm),?_,?_⟩,
      Or.inl (List.perm_append_comm (l₁:=[[x]]))⟩
    · intro b h
      rcases List.mem_cons.mp h with rfl|h
      · simpa [room] using sub_nonneg.mpr hxy
      exact ha _ h
    · intro hs
      rcases hd with hd|⟨h1,_⟩
      · exact ⟨([y],[x]), List.mem_cons_self, by simpa [room] using hd⟩
      obtain ⟨b,hb,h'⟩ := hb (lt_of_lt_of_le hs h1)
      exact ⟨b,List.mem_cons_of_mem _ hb,h1.trans h'⟩
  · subst P
    obtain ⟨⟨C,F⟩,hm,hcf⟩ := List.mem_map.mp (hp.subset (by simp : B ∈ l ++ B :: u))
    change C = B at hcf
    subst C
    obtain ⟨a,c,rfl⟩ := List.mem_iff_append.mp hm
    have hp' : (l++u).Perm (virtual a ++ virtual c) := by
      simp only [virtual,List.map_append,List.map_cons] at hp ⊢
      exact (List.perm_middle.symm.trans (hp.trans List.perm_middle)).cons_inv
    let b' : Cell := (B',x::F)
    have hr : room b' = room (B,F) + (y.size-x.size) := by
      simp only [room,b',load_cons,load_perm hb',load_append,load_nil]
      ring
    have h0 := ha (B,F) (by simp)
    refine ⟨a ++ b' :: c, ⟨?_,?_,?_⟩, ?_⟩
    · simp only [virtual,b',List.map_append,List.map_cons]
      exact hq.trans (List.perm_middle.trans (List.perm_cons_append_cons _ hp'))
    · intro b h
      rcases List.mem_append.mp h with h|h
      · exact ha b (List.mem_append.mpr (Or.inl h))
      rcases List.mem_cons.mp h with rfl|h
      · linarith
      exact ha b (by simp [h])
    · intro hs
      rcases hd with hd|⟨h1,_⟩
      · exact ⟨b',by simp, by linarith⟩
      obtain ⟨b,hb,h'⟩ := hb (lt_of_lt_of_le hs h1)
      rcases List.mem_append.mp hb with h|h
      · exact ⟨b,List.mem_append.mpr (Or.inl h),h1.trans h'⟩
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨b',by simp, by linarith⟩
      exact ⟨b,by simp [h],h1.trans h'⟩
    · simp only [physical,b',List.map_append,List.map_cons]
      exact Or.inr ⟨_,F,_,x::F,rfl,List.Perm.refl _,List.perm_append_comm (l₁:=[x])⟩

lemma fill {P : Bins} {D : Book} (x : Item) {r s : ℝ}
    (h : Rel P D r) (hs : 0 ≤ s) (hr : x.size+s ≤ r) :
    ∃ E, Rel P E s ∧ NoReloc (physical D) (physical E) x := by
  obtain ⟨hp,ha,hb⟩ := h
  obtain ⟨⟨B,F⟩,hm,h0⟩ := hb (by linarith [x.pos])
  obtain ⟨a,c,rfl⟩ := List.mem_iff_append.mp hm
  let b' : Cell := (B,x::F)
  have hr' : s ≤ room b' := by
    change r ≤ load B - load F at h0
    change s ≤ load B - load (x::F)
    rw [load_cons];linarith
  refine ⟨a ++ b' :: c,⟨?_,?_,fun _ => ⟨b',by simp,hr'⟩⟩,?_⟩
  · simpa only [virtual,List.map_append,List.map_cons,b'] using hp
  · intro b h
    rcases List.mem_append.mp h with h|h
    · exact ha b (List.mem_append.mpr (Or.inl h))
    rcases List.mem_cons.mp h with rfl|h
    · exact hs.trans hr'
    exact ha b (by simp [h])
  · simp only [physical,b',List.map_append,List.map_cons]
    exact Or.inr ⟨_,F,_,x::F,rfl,List.Perm.refl _,List.perm_append_comm (l₁:=[x])⟩

theorem phys_safe {P : Bins} {D : Book} {r : ℝ} (h : Rel P D r)
    (hf : ∀ b ∈ P, load b ≤ 1) : ∀ b ∈ physical D, load b ≤ 1 := by
  intro b hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  have h1 := hf c.1 (h.1.symm.subset (List.mem_map.mpr ⟨c,hc,rfl⟩))
  exact (sub_nonneg.mp (h.2.1 _ hc)).trans h1

end
end WU6
