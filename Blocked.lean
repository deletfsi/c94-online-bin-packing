module
-- WU. A reordered witness. The stream sends every L last.
public import Orders

@[expose] public section


namespace WU6.Blocked
open Classical C94 C94.Cert C94.Six
open C94.Obstruction (positive_bound err money)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000

def short := [x1,x582,x870,x865,x846]
def bad (n : ℕ) := copiesOf short n ++ List.replicate n x342

lemma shift (a b : Item) (l : List Item) (n : ℕ) :
    (copiesOf (a::l) n ++ List.replicate n b).Perm (copiesOf (a::b::l) n) := by
  refine (rearrange _ _ _).symm.trans ?_
  unfold copiesOf
  induction n with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons]
    exact (List.Perm.swap a b l).append ih

lemma perm (n : ℕ) : (bad n).Perm (copies n) := by
  unfold bad short copies row6
  exact shift x1 x342 [x582,x870,x865,x846] n

lemma best (n : ℕ) : OPT (bad n) = n := (opt_perm (perm n)).trans (copy_opt n)

abbrev run (I : List Item) := finalState c94 I

lemma passing {I J : List Item} {c : Cursor} (hc : (run I).pos = c)
    (h : ∀ x ∈ J, next c x = (c,[x])) :
    (run (I++J)).pos = c ∧ (run (I++J)).input = (run I).input ++ J := by
  induction J using List.reverseRecOn with
  | nil => simp [hc]
  | append_singleton J x ih =>
    obtain ⟨h1,h2⟩ := ih (fun y hy => h y (List.mem_append_left _ hy))
    have hx := h x (by simp)
    rw [←List.append_assoc]
    obtain ⟨a,b⟩ := step_fields c94 (I++J) x
    change (finalState _ _).pos = _ at h1
    change (finalState _ _).input = _ at h2
    rw [h1,hx] at a b
    rw [h2,List.append_assoc (run I).input] at b
    exact ⟨a,b⟩

lemma skipped {x : Item} (h : x ∈ short) :
    next (beginAt 0) x = (beginAt 0,[x]) := by
  have hn : ¬ accepts true x := by
    simp only [short,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [accepts,x1,x582,x870,x865,x846,size,units,Item.size]
  change (if accepts true x then _ else (beginAt 0,[x])) = _
  exact ite_eq_right hn

lemma pre_stage (n : ℕ) :
    (run (copiesOf short n)).pos = beginAt 0 ∧
    (run (copiesOf short n)).input = copiesOf short n := by
  have hx : ∀ x ∈ copiesOf short n, next (beginAt 0) x = (beginAt 0,[x]) := by
    intro x hx
    obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hx
    rw [(List.mem_replicate.mp hl).2] at hm
    exact skipped hm
  have h := passing (I:=[]) (c:=beginAt 0) rfl hx
  simpa only [List.nil_append,show (run []).input = [] from rfl] using h

def afterL := advance program.tail 0
lemma start : next (beginAt 0) x342 = (afterL,[fake .u]) := by
  have ha : accepts true x342 := by norm_num [accepts,x342,Item.size,size,units]
  change (if accepts true x342 then (afterL,[fake .u]) else _) = _
  exact ite_eq_left ha
lemma waitL : next afterL x342 = (afterL,[x342]) := by
  have hn : ¬ accepts false x342 := by norm_num [accepts,x342,Item.size,size,units]
  change (if accepts false x342 then _ else (afterL,[x342])) = _
  exact ite_eq_right hn

theorem virtual_bad (n : ℕ) : (run (bad (n+1))).input =
    copiesOf short (n+1) ++ [fake .u] ++ List.replicate n x342 := by
  let J := copiesOf short (n+1)
  obtain ⟨ha,hb⟩ := pre_stage (n+1)
  obtain ⟨hx,hy⟩ := step_fields c94 J x342
  change (finalState c94 J).pos = _ at ha
  change (finalState c94 J).input = _ at hb
  rw [ha,start] at hx hy
  rw [hb] at hy
  have hp := (passing (I:=J++[x342]) (J:=List.replicate n x342) (c:=afterL) hx
    (by intro x h; rw [(List.mem_replicate.mp h).2];exact waitL)).2
  unfold run at hp
  rw [hy,List.append_assoc J [x342]] at hp
  rw [bad,List.replicate_succ]
  exact hp
end
end WU6.Blocked
