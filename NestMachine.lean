module
-- WU. Reserve no physical space outside a single open slot bin.
public import NestPrice

@[expose] public section

namespace WUChannel.Slots
open Classical C94 C94.Cert C94.Temporal.Reduced
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

def seek (i : ℕ) (x : Item) : Prop := if i = 0 then H x else A x
def advance (i : ℕ) (x : Item) : ℕ := if seek (i%4) x then i+1 else i
def step (s : Memory) (x : Item) : Memory :=
  if seek s.front.length x then
    if s.front.length = 3 then ⟨[],(x::s.front)::s.closed,s.rest⟩
    else ⟨x::s.front,s.closed,s.rest⟩
  else ⟨s.front,s.closed,s.rest ++ [x]⟩

def partialOK (b : List Item) : Prop :=
  load b ≤ 68/160 + 23/160 * b.length ∧
  (b ≠ [] → ∀ w, Pays w → limit/2 - 98/1000 + 98/1000*b.length ≤ weightOf w b)
def safe (s : Memory) : Prop :=
  s.front.length < 4 ∧ partialOK s.front ∧
  ∀ b ∈ s.closed, load b ≤ 1 ∧ ∀ w, Pays w → 1 + 157206000001/2000000000000 ≤ weightOf w b

lemma base : partialOK [] := by simp [partialOK];norm_num
lemma add {x : Item} {b : List Item} (h : partialOK b) (hx : seek b.length x) :
    partialOK (x::b) := by
  unfold partialOK
  simp only [load_cons,List.length_cons,Nat.cast_add,Nat.cast_one,sum_cons]
  by_cases hb : b = []
  · subst b
    have hv : H x := hx
    rw [load_nil,List.length_nil,Nat.cast_zero]
    refine ⟨by linarith [hv.2],fun _ w hw => ?_⟩
    rw [show weightOf w [] = 0 from rfl]
    linarith [hw.1 _ hv]
  have ha : A x := by simpa [seek,hb] using hx
  exact ⟨by linarith [h.1,Asize _ ha],fun _ w hw => by linarith [hw.2 x ha,h.2 hb w hw]⟩

lemma fit {b : List Item} (h : partialOK b) (hn : b.length ≤ 4) : load b ≤ 1 := by
  have ha : (b.length:ℝ) ≤ 4 := by exact_mod_cast hn
  linarith [h.1]

lemma keep (s : Memory) (x : Item) (hs : safe s) : safe (step s x) := by
  unfold step
  split
  · rename_i hh
    have ha := add hs.2.1 hh
    split
    · rename_i ht
      refine ⟨show 0 < 4 by decide,base,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with he|he
      · subst b
        refine ⟨fit ha (by simp [ht]),fun w hw => ?_⟩
        have hp := ha.2 (by simp) w hw
        norm_num [limit,ht] at hp ⊢
        exact hp
      · exact hs.2.2 _ he
    · change (x::s.front).length < 4 ∧ _
      exact ⟨by rw [List.length_cons];have := hs.1;omega,ha,hs.2.2⟩
  · exact hs

lemma push (s : Memory) (x : Item) :
    NoReloc (showBins s) (showBins ⟨x::s.front,s.closed,s.rest⟩) x := by
  cases h : s.front with
  | nil => simpa only [showBins,h,shown,List.nil_append,List.cons_append] using
      extra (s.closed ++ WU6.G.packing s.rest) x
  | cons y l =>
    simp only [showBins,h,shown,List.cons_append,List.nil_append]
    exact Or.inr ⟨[],y::l,s.closed ++ WU6.G.packing s.rest,x::y::l,rfl,List.Perm.refl _,
      (show ([x]++(y::l)).Perm ((y::l)++[x]) from List.perm_append_comm)⟩

lemma online (s : Memory) (x : Item) : NoReloc (showBins s) (showBins (step s x)) x := by
  unfold step
  split
  · split <;> exact push s x
  · have hc : NoReloc (WU6.G.packing s.rest) (WU6.G.packing (s.rest++[x])) x := by
      unfold Constant94a.OnlineAlg.packing
      rw [Constant94a.OnlineAlg.run_append_single]
      exact WU6.G.noReloc _ _ (WU6.G.inv_run _)
    exact prepend (shown s.front++s.closed) hc

def alg : OnlineAlg where
  σ := Memory
  init := init
  step := step
  pack := showBins
  inv := safe
  inv_init := ⟨by decide,base,by simp [init]⟩
  inv_step := keep
  pack_init := rfl
  noReloc := fun s x _ => online s x

theorem feasible : alg.Feasible := by
  intro I
  let s : Memory := alg.run I
  have h : safe s := alg.inv_run I
  change ∀ b ∈ showBins s, load b ≤ 1
  intro b hb
  rcases List.mem_append.mp hb with hS|hc
  · rcases List.mem_append.mp hS with hB|hC
    · have he : b = s.front := by
        cases ht : s.front with
        | nil => rw [ht] at hB;contradiction
        | cons x l => rw [ht] at hB;exact List.mem_singleton.mp hB
      rw [he];exact fit h.2.1 (le_of_lt h.1)
    · exact (h.2.2 b hC).1
  · exact (WU6.safe c94 c94_feasible) _ b hc
end
end WUChannel.Slots
