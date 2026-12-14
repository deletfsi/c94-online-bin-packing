module
-- WU. Three orders for arbitrary additional items after each L,A pair.
public import Discount
public import Lower6

@[expose] public section

namespace WU6
open Classical C94 C94.Cert C94.Six C94.Temporal.Reduced
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def copiesOf (l : List Item) (n : ℕ) := (List.replicate n l).flatten
lemma rearrange (l : List Item) (x : Item) (n : ℕ) :
    (copiesOf (x::l) n).Perm (copiesOf l n ++ List.replicate n x) := by
  unfold copiesOf
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ,List.flatten_cons,List.cons_append,List.append_assoc]
    refine List.Perm.trans (List.Perm.cons x (List.Perm.append_left l ih)) ?_
    rw [←List.append_assoc l,←List.append_assoc l]
    exact List.perm_middle.symm

theorem opt_perm {A B : List Item} (ht : A.Perm B) : OPT A = OPT B := by
  have hmon {I J : List Item} (h : I.Perm J) : OPT I ≤ OPT J := by
    obtain ⟨P,⟨hf,hp⟩,he⟩ := OPT_spec J
    exact (OPT_le (I:=I) (P:=P) ⟨hf,hp.trans h.symm⟩).trans he.le
  exact le_antisymm (hmon ht) (hmon ht.symm)

def three (h : Item) (T : List Item) (n : ℕ) (I : List Item) : Prop :=
  I = copiesOf (h::T) n ∨
  I = List.replicate n h ++ copiesOf T n ∨
  I = copiesOf T n ++ List.replicate n h

lemma three_perm {h : Item} {T I : List Item} {n : ℕ} (ho : three h T n I) :
    I.Perm (copiesOf (h::T) n) := by
  rcases ho with rfl|rfl|rfl
  · exact List.Perm.refl _
  · exact List.perm_append_comm.trans (rearrange T h n).symm
  · exact (rearrange T h n).symm

lemma repeat_sub {L T : List Item} (hs : L.Sublist T) (n : ℕ) :
    (copiesOf L n).Sublist (copiesOf T n) := by
  unfold copiesOf
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons]
    exact hs.append ih

theorem three_bound (hc : Coverage packets) {h l a : Item} {T I : List Item} {n : ℕ}
    (hl : accepts true l) (ha : accepts false a) (ho : three h (l::a::T) n I)
    (hn : OPT (copiesOf (h::l::a::T) n) ≤ n) :
    (G.cost I:ℝ) ≤ (1554522242668:ℝ)/1000000000000 * OPT I + 7966 := by
  have he := (opt_perm (three_perm ho)).le.trans hn
  have hp : Pairs n (copiesOf [l,a] n) := by
    unfold copiesOf
    clear he hn ho
    induction n with
    | zero => exact Pairs.nil
    | succ n ih =>
      rw [List.replicate_succ,List.flatten_cons]
      exact Pairs.next hl ha (by exact ih)
  apply (targets hc hp _).2.1 he
  have hs : [l,a].Sublist (l::a::T) :=
    ((List.nil_sublist T).cons_cons a).cons_cons l
  rcases ho with rfl|rfl|rfl
  · exact repeat_sub (hs.cons h) n
  · exact (repeat_sub hs n).trans (List.sublist_append_right _ _)
  · exact (repeat_sub hs n).trans (List.sublist_append_left _ _)

def tail6 := [x342,x582,x870,x865,x846]
theorem new_three (hc : Coverage packets) {I : List Item} {n : ℕ}
    (ho : three x1 tail6 n I) :
    OPT I = n ∧ (G.cost I:ℝ) ≤ (1554522242668:ℝ)/1000000000000 * OPT I + 7966 := by
  refine ⟨(opt_perm (three_perm ho)).trans (copy_opt n),?_⟩
  unfold tail6 at ho
  exact three_bound hc (by norm_num [accepts,x342,Item.size,size,units])
    (by norm_num [accepts,x582,Item.size,size,units]) ho (copy_opt n).le

def old (q : ℕ) (h : 2 ≤ q) : Item :=
  ⟨1/q + 1/149321865,by have : 0 < q := by omega
                        positivity,
    by have he : (2:ℝ) ≤ q := by exact_mod_cast h
       have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) he
       linarith⟩
def oldH := old 2 (by decide)
def oldT := [old 3 (by decide),old 7 (by decide),old 146 (by decide),
  old 121 (by decide),old 115 (by decide)]

theorem old_three (hc : Coverage packets) {I : List Item} {n : ℕ}
    (ho : three oldH oldT n I) :
    (G.cost I:ℝ) ≤ (1554522242668:ℝ)/1000000000000 * OPT I + 7966 := by
  have hf : load (oldH::oldT) ≤ 1 := by
    simp only [oldH,oldT,load_cons,load_nil]
    norm_num [old,Item.size]
  have hn : OPT (copiesOf (oldH::oldT) n) ≤ n := by
    have h : IsPacking (copiesOf (oldH::oldT) n) (List.replicate n (oldH::oldT)) := by
      refine ⟨fun b hb => ?_, List.Perm.refl _⟩
      rw [(List.mem_replicate.mp hb).2];exact hf
    simpa using OPT_le h
  unfold oldT at ho
  exact three_bound hc (by norm_num [accepts,old,Item.size,size,units])
    (by norm_num [accepts,old,Item.size,size,units]) ho hn

end
end WU6
