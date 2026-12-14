module
-- WU. A common adverse order. Deliver small items first, then H, then L.
public import NestOrder

@[expose] public section

namespace WUChannel.Slots.Early
open Classical C94 C94.Cert C94.Six
open WU6 (copiesOf rearrange)
open C94.Obstruction (money err positive_bound)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 19000

def smalls := [x582,x870,x865,x846]
def pack (n : ℕ) := copiesOf smalls n
def pre (n : ℕ) := pack n ++ List.replicate n x1
def bad (n : ℕ) := pre n ++ List.replicate n x342
def cut (n : ℕ) := pack (n+1) ++ List.replicate n x1
def rest (n : ℕ) := cut n ++ List.replicate (n+1) x342

lemma perm (n : ℕ) : (bad n).Perm (copies n) :=
  ((rearrange smalls x1 n).symm.append_right (List.replicate n x342)).trans
    (WU6.Blocked.perm n)
lemma best (n : ℕ) : OPT (bad n) = n := (WU6.opt_perm (perm n)).trans (copy_opt n)

lemma forward (f p : List Item) (J : List Item)
    (h : ∀ x ∈ J, ¬seek f.length x) :
    J.foldl step ⟨f,[],p⟩ = ⟨f,[],p++J⟩ := by
  induction J generalizing p with
  | nil => simp
  | cons x J ih =>
    rw [List.foldl_cons,step,ite_eq_right (h x List.mem_cons_self)]
    rw [ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy)),List.append_assoc]
    rfl

lemma mem_pack {x : Item} {n : ℕ} (hx : x ∈ pack n) : x ∈ smalls := by
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hx
  rw [(List.mem_replicate.mp hl).2] at hm
  exact hm

lemma skipSmall (n : ℕ) : (pack n).foldl step init = ⟨[],[],pack n⟩ := by
  have h : ∀ x ∈ pack n, ¬seek ([]:List Item).length x := by
    intro x hx
    change ¬H x
    have hm := mem_pack hx
    simp only [smalls,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> norm_num [H,x582,x870,x865,x846,Item.size]
  exact forward [] [] (pack n) h

lemma run_bad (n : ℕ) : alg.run (bad (n+1)) = (⟨[x1],[],rest n⟩ : Memory) := by
  have hH : H x1 := by norm_num [x1,H,Item.size]
  have h1 : ¬seek [x1].length x1 := by
    intro hh;have h := Asize x1 hh;linarith [hH.1]
  have hL : ¬seek [x1].length x342 := by
    intro hh;have h := Asize x342 hh;norm_num [x342,Item.size] at h
  have ht : step ⟨[],[],pack (n+1)⟩ x1 = ⟨[x1],[],pack (n+1)⟩ := by
    simp [step,seek,hH]
  change (bad (n+1)).foldl step init = _
  rw [bad,pre,List.foldl_append,List.foldl_append,skipSmall,List.replicate_succ,
      List.foldl_cons,ht,forward [x1] (pack (n+1)) (List.replicate n x1) (by intro x h;rw [(List.mem_replicate.mp h).2];exact h1),
      forward [x1] _ (List.replicate (n+1) x342) (by intro x h;rw [(List.mem_replicate.mp h).2];exact hL)]
  rfl

lemma virtual_pre (n : ℕ) :
    (WU6.Blocked.run (cut n)).pos = WU6.beginAt 0 ∧
    (WU6.Blocked.run (cut n)).input = cut n := by
  have hx : ∀ x ∈ cut n, WU6.next (WU6.beginAt 0) x = (WU6.beginAt 0,[x]) := by
    intro x hx
    apply WU6.Blocked.skipped
    rcases List.mem_append.mp hx with ha|ha
    · exact List.mem_cons_of_mem x1 (mem_pack ha)
    · rw [(List.mem_replicate.mp ha).2];exact List.mem_cons_self
  have h := WU6.Blocked.passing (I:=[]) (c:=WU6.beginAt 0) rfl hx
  simpa only [List.nil_append,show (WU6.Blocked.run []).input = [] from rfl] using h

open WU6 (finalState step_fields)
open WU6.Blocked (afterL passing start waitL)
lemma virtual_bad (n : ℕ) : (WU6.Blocked.run (rest n)).input =
    cut n ++ [WU6.fake .u] ++ List.replicate n x342 := by
  obtain ⟨ha,hb⟩ := virtual_pre n
  obtain ⟨hx,hy⟩ := step_fields c94 (cut n) x342
  change (finalState c94 (cut n)).pos = _ at ha
  change (finalState c94 (cut n)).input = _ at hb
  rw [ha,start] at hx hy
  rw [hb] at hy
  have hp := (passing (I:=cut n++[x342]) (J:=List.replicate n x342) (c:=afterL) hx
    (by intro x h;rw [(List.mem_replicate.mp h).2];exact waitL)).2
  unfold WU6.Blocked.run at hp
  rw [hy,List.append_assoc (cut n) [x342]] at hp
  rw [rest,List.replicate_succ]
  exact hp

end
end WUChannel.Slots.Early
