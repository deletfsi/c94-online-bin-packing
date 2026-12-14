module
-- WU. How much interaction must survive across three successive size phases?
public import Results6

@[expose] public section

namespace WU6.Frontier
open Classical C94 C94.Cert C94.Six
open C94.Obstruction (money err positive_bound)
open WUChannel (sum_cons sum_app per_item)
open WUChannel.Slots.Early (bad best perm)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 16000

def pureBin (b : List Item) : Prop :=
  (∀ x ∈ b, x.size ≤ 1/3) ∨
  (∀ x ∈ b, 1/3 < x.size ∧ x.size ≤ 1/2) ∨
  (∀ x ∈ b, 1/2 < x.size)

def bridges (P : List (List Item)) : ℕ := P.countP (fun b => decide (¬ pureBin b))

def cap (d : ℝ) (x : Item) :=
  if 1/2 < x.size then 1 else if 1/3 < x.size then min (1/2) (x.size + d) else x.size

lemma part {d : ℝ} (hd : 0 ≤ d) (he : d ≤ 1/2) (b : List Item) :
    (load b ≤ 1/3 → weightOf (cap d) b ≤ load b) ∧
    (load b ≤ 1/2 → weightOf (cap d) b ≤ load b + d) ∧
    (load b ≤ 2/3 → weightOf (cap d) b ≤ load b + 1/2) ∧
    (load b ≤ 1 → weightOf (cap d) b ≤ load b + 1/2 + d) := by
  induction b with
  | nil => simp [weightOf];constructor <;> linarith
  | cons x b ih =>
    rw [load_cons,sum_cons]
    have hx := x.pos
    have hb := load_nonneg b
    by_cases hh : 1/2 < x.size
    · rw [cap,ite_eq_left hh]
      refine ⟨by intro h;linarith,by intro h;linarith,?_,?_⟩
      · intro h;linarith [ih.1 (by linarith)]
      · intro h;linarith [ih.2.1 (by linarith)]
    rw [cap,ite_eq_right hh]
    by_cases hm : 1/3 < x.size
    · rw [ite_eq_left hm]
      have hu : min (1/2) (x.size+d) ≤ x.size+d := min_le_right _ _
      refine ⟨by intro h;linarith,?_,?_,?_⟩
      · intro h;linarith [ih.1 (by linarith)]
      · intro h;linarith [ih.1 (by linarith)]
      · intro h;linarith [ih.2.2.1 (by linarith)]
    rw [ite_eq_right hm]
    refine ⟨?_,?_,?_,?_⟩
    · intro h;linarith [ih.1 (by linarith)]
    · intro h;linarith [ih.2.1 (by linarith)]
    · intro h;linarith [ih.2.2.1 (by linarith)]
    · intro h;linarith [ih.2.2.2 (by linarith)]

lemma pure_cap (d : ℝ) (b : List Item) (hf : load b ≤ 1) (hp : pureBin b) :
    weightOf (cap d) b ≤ 1 := by
  rcases hp with h|h|h
  · have he : weightOf (cap d) b = load b := by
      unfold weightOf load
      congr 1
      apply List.map_congr_left
      intro x hx
      rw [cap,ite_eq_right (by linarith [h x hx]),ite_eq_right (by linarith [h x hx])]
    exact he.le.trans hf
  · have hl : b.length ≤ 2 := by
      match b with
      | [] | [_] | [_,_] => simp
      | x::y::z::t =>
        simp only [load_cons] at hf
        linarith [(h x (by simp)).1,(h y (by simp)).1,(h z (by simp)).1,load_nonneg t]
    have hu := List.sum_le_length_nsmul (b.map (cap d)) (1/2:ℝ) (by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
      rw [cap,ite_eq_right (not_lt.mpr (h x hx).2),ite_eq_left (h x hx).1]
      exact min_le_left _ _)
    rw [List.length_map,nsmul_eq_mul] at hu
    have hl' : (b.length:ℝ) ≤ 2 := by exact_mod_cast hl
    unfold weightOf
    linarith
  · match b with
    | [] => simp [weightOf]
    | [x] => rw [sum_cons,cap,ite_eq_left (h x (by simp)),show weightOf (cap d) [] = 0 from rfl,add_zero]
    | x::y::t =>
      simp only [load_cons] at hf
      linarith [h x (by simp),h y (by simp),load_nonneg t]

theorem capacity {d : ℝ} (hd : 0 ≤ d) (he : d ≤ 1/2)
    (P : List (List Item)) (hf : ∀ b ∈ P, load b ≤ 1) :
    weightOf (cap d) P.flatten ≤ P.length + (1/2+d)*bridges P := by
  induction P with
  | nil => simp [weightOf,bridges]
  | cons b P ih =>
    have hh := hf b List.mem_cons_self
    have ha := ih (fun l hl => hf l (List.mem_cons_of_mem b hl))
    rw [List.flatten_cons,sum_app,List.length_cons,Nat.cast_add,Nat.cast_one]
    by_cases hp : pureBin b
    · rw [show bridges (b::P) = bridges P by simp [bridges,hp]]
      linarith only [ha,pure_cap d b hh hp]
    · rw [show bridges (b::P) = bridges P + 1 by simp [bridges,hp],
        Nat.cast_add,Nat.cast_one]
      linarith only [ha,(part hd he b).2.2.2 hh,hh]
end
end WU6.Frontier
