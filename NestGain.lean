module
-- WU. A certified discount for each completed four-item subsequence.
public import NestMachine

@[expose] public section

namespace WUChannel.Slots
open Classical C94 C94.Cert C94.Temporal.Reduced
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def rank (s : Memory) := 4*s.closed.length + s.front.length
def count (I : List Item) := I.foldl advance 0 / 4

lemma rank_step (s : Memory) (x : Item) (hs : safe s) :
    rank (step s x) = advance (rank s) x := by
  have h := hs.1
  have hp : rank s % 4 = s.front.length := by unfold rank;omega
  rw [advance,hp,step]
  split
  · split <;> simp only [rank,List.length_cons,List.length_nil] <;> omega
  · rfl

lemma rank_run (I : List Item) : rank (alg.run I) = I.foldl advance 0 := by
  induction I using List.reverseRecOn with
  | nil => rfl
  | append_singleton I x ih =>
    rw [Constant94a.OnlineAlg.run_append_single,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact (rank_step _ _ (alg.inv_run I)).trans (congrArg (fun n => advance n x) ih)

lemma count_eq (I : List Item) : count I = (Memory.closed (alg.run I)).length := by
  have hc : safe (alg.run I) := alg.inv_run I
  have h := hc.1
  rw [count,← rank_run];unfold rank;omega

lemma advance_le (i k : ℕ) (x : Item) (hi : i ≤ k) : advance i x ≤ advance k x := by
  rcases hi.eq_or_lt with h|h
  · rw [h]
  unfold advance;split_ifs <;> omega

lemma subsequence {L I : List Item} (h : L.Sublist I) (i k : ℕ) (h₀ : i ≤ k) :
    L.foldl advance i ≤ I.foldl advance k := by
  induction h generalizing i k with
  | slnil => exact h₀
  | cons x _ ih =>
    rw [List.foldl_cons];apply ih;unfold advance;split <;> omega
  | cons_cons x _ ih =>
    rw [List.foldl_cons,List.foldl_cons];exact ih _ _ (advance_le i k x h₀)

lemma bill (s : Memory) (h : safe s) (w : Item → ℝ) (hn : ∀ x, 0 ≤ w x) (hp : Pays w) :
    ((shown s.front ++ s.closed).length:ℝ) + 157206000001/2000000000000*s.closed.length ≤
      weightOf w (shown s.front ++ s.closed).flatten + 1 := by
  have hc : (1+157206000001/2000000000000) * s.closed.length ≤ weightOf w s.closed.flatten := by
    rw [weightOf_flatten]
    have hi := list_sum_le (l:=s.closed) (f:=fun _ => (1+157206000001/2000000000000:ℝ)) (g:=weightOf w)
      (fun b hb => (h.2.2 b hb).2 w hp)
    simpa only [List.map_const',List.sum_replicate,nsmul_eq_mul,mul_comm] using hi
  have hf : 0 ≤ weightOf w (shown s.front).flatten :=
    List.sum_nonneg fun x hx => by obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx;exact hn y
  have hu : ((shown s.front).length:ℝ) ≤ 1 := by cases s.front <;> simp [shown]
  rw [List.length_append,Nat.cast_add,List.flatten_append,sum_app]
  linarith

theorem savings (hc : Coverage packets) (I : List Item) :
    (alg.cost I:ℝ) + 157206000001/2000000000000*count I + (16519227:ℝ)/12500000 * WU6.count (alg.run I).rest ≤ limit*OPT I + 7965 := by
  let s : Memory := alg.run I
  obtain ⟨w,hb,hn,hp,hw⟩ := backing hc s.rest
  have hh := bill s (alg.inv_run I) w hn hp
  have hW : weightOf w I ≤ limit*OPT I := by
    obtain ⟨P, ⟨hfit,hperm⟩, hlen⟩ := OPT_spec I
    rw [← weightOf_perm _ hperm, weightOf_flatten, ← hlen]
    have := List.sum_le_length_nsmul (P.map (weightOf w)) limit (by
      intro r hr; obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hr; exact hb b (hfit b hb'))
    simpa [mul_comm] using this
  rw [count_eq]
  refine le_trans ?_ (add_le_add_left hW 7965)
  rw [← weightOf_perm w (alg.pack_perm I)]
  change ((showBins s).length:ℝ) + 157206000001/2000000000000*s.closed.length + (16519227:ℝ)/12500000 * WU6.count s.rest ≤ weightOf w (showBins s).flatten + 7965
  unfold showBins
  rw [List.length_append,Nat.cast_add,List.flatten_append,sum_app,weightOf_perm w (WU6.G.pack_perm s.rest)]
  change ((WU6.G.packing s.rest).length:ℝ) + (16519227:ℝ)/12500000 * WU6.count s.rest ≤ _ at hw
  linarith

end
end WUChannel.Slots
