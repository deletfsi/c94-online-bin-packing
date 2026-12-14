module
-- The adapter uses only the next input and its current state.
public import Cycle

@[expose] public section

namespace WU6
open C94 Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

def next (c : Cursor) (x : Item) : Cursor × List Item :=
  match c.todo with
  | [] => (c,[x])
  | (b,j)::l => if accepts b x then (advance l c.done,emit j x) else (c,[x])

structure State where
  pos : Cursor
  input : List Item
  book : Book

variable (B : OnlineAlg)
def sound (s : State) : Prop :=
  s.pos.ok ∧ Rel (B.packing s.input) s.book (size (need s.pos.todo))

theorem realStep (J : List Item) (x : Item) :
    NoReloc (B.packing J) (B.packing (J++[x])) x := by
  unfold Constant94a.OnlineAlg.packing
  rw [Constant94a.OnlineAlg.run_append_single]
  exact B.noReloc _ _ (B.inv_run J)

theorem ready (s : State) (x : Item) (h : sound B s) :
    ∃ E, sound B ⟨(next s.pos x).1,s.input ++ (next s.pos x).2,E⟩ ∧
      NoReloc (physical s.book) (physical E) x := by
  obtain ⟨⟨l,n⟩,J,D⟩ := s
  rcases h with ⟨h1,h2⟩
  have normal {r : ℝ} (hr : Rel (B.packing J) D r) :=
    place (x:=x) (s:=r) hr (realStep B J x) (Or.inr ⟨le_rfl,le_rfl⟩) le_rfl
  cases l with
  | nil => exact absurd h1.2.1 (by simp)
  | cons j l =>
    obtain ⟨b,j⟩ := j
    dsimp only at h1 h2
    obtain ⟨_,hd,hok,_⟩ := tail_ok _ _ _ _ h1
    simp only [next,sound]
    split
    · rename_i hx
      simp only [adv_need]
      have hnn : 0 ≤ size (need l) := by unfold size; positivity
      suffices ∃ E, Rel (B.packing (J ++ emit j x)) E (size (need l)) ∧
          NoReloc (physical D) (physical E) x by
        obtain ⟨E,hE,hp⟩ := this
        exact ⟨E,⟨hok,hE⟩,hp⟩
      cases j with
      | start z =>
        have hfr : x.size + size (need l) ≤ (fake z).size := by
          have hn : (units b:ℝ) + need l ≤ reserve z := by exact_mod_cast hd z rfl
          have hx' := hx.2
          change _ ≤ size (reserve z)
          unfold size at hx' ⊢
          linarith
        exact place h2 (realStep B J (fake z)) (Or.inl (by linarith)) (by linarith)
      | put =>
        simp only [emit,List.append_nil]
        simp only [need] at h2
        refine fill x h2 hnn ?_
        have hh := hx.2
        unfold size at hh ⊢
        push_cast
        linarith
      | pass =>
        simp only [need] at h2
        exact normal h2
    · obtain ⟨E,hE,hp⟩ := normal h2
      exact ⟨E,⟨h1,hE⟩,hp⟩

def step (s : State) (x : Item) : State :=
  if h : sound B s then
    ⟨(next s.pos x).1,s.input ++ (next s.pos x).2,choose (ready B s x h)⟩
  else s
def machine : OnlineAlg where
  σ := State
  init := ⟨beginAt 0,[],[]⟩
  step := step B
  pack := fun s => physical s.book
  inv := sound B
  inv_init := by
    refine ⟨begin_ok _,?_,?_,?_⟩
    · change (B.pack B.init).Perm []
      rw [B.pack_init]
    · simp
    · simp [beginAt,verified.2.2,size]
  inv_step := by
    intro s x h
    change sound B s at h
    rw [step,dite_eq_left h]
    exact (choose_spec (ready B s x h)).1
  pack_init := rfl
  noReloc := by
    intro s x h
    change sound B s at h
    rw [step,dite_eq_left h]
    exact (choose_spec (ready B s x h)).2

def finalState (I : List Item) : State := (machine B).run I
lemma correct (I : List Item) : sound B (finalState B I) := (machine B).inv_run I
theorem safe (hB : B.Feasible) : (machine B).Feasible := by
  intro I
  exact phys_safe (correct B I).2 (hB _)
theorem num_bins (I : List Item) :
    (machine B).cost I = B.cost (finalState B I).input := by
  have h := (correct B I).2.1.length_eq
  change (physical (finalState B I).book).length = _
  simpa only [physical,virtual,List.length_map,Constant94a.OnlineAlg.cost] using h.symm

lemma step_fields (I : List Item) (x : Item) :
    (finalState B (I++[x])).pos = (next (finalState B I).pos x).1 ∧
    (finalState B (I++[x])).input = (finalState B I).input ++ (next (finalState B I).pos x).2 := by
  have h : finalState B (I++[x]) = step B (finalState B I) x :=
    Constant94a.OnlineAlg.run_append_single _ _ _
  rw [h,step,dite_eq_left (correct B I)]
  exact ⟨rfl,rfl⟩

theorem rank_next (c : Cursor) (x : Item) (hc : c.ok) :
    (next c x).1.rank = tick c.rank x := by
  obtain ⟨l,n⟩ := c
  cases l with
  | nil => exact absurd hc.2.1 (by simp)
  | cons m l =>
    obtain ⟨b,j⟩ := m
    rw [tick_cons _ _ _ _ _ hc]
    simp only [next]
    split
    · exact (tail_ok b j l n hc).2.2.2
    · rfl

lemma rank_run (I : List Item) :
    (finalState B I).pos.rank = I.foldl tick 0 := by
  induction I using List.reverseRecOn with
  | nil =>
    change (beginAt 0).rank = 0
    simp [Cursor.rank,beginAt,verified.2.1]
  | append_singleton I x ih =>
    rw [(step_fields B I x).1,rank_next _ _ (correct B I).1,ih,List.foldl_append]
    rfl

def count (I : List Item) := I.foldl tick 0 / 180
lemma complete (I : List Item) : count I = (finalState B I).pos.done := by
  rw [count,← rank_run B]
  have h := (correct B I).1
  unfold Cursor.ok at h
  unfold Cursor.rank
  omega
end
end WU6
