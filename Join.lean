module
public import Extras

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
abbrev Pair := Record × Parcel
def Good (u : Pair) : Prop := chart.all (low u.1 u.2) = true ∧ extra u.1 u.2 = true
def Checked (xs : List Pair) : Prop := ∀ u ∈ xs, Good u
theorem more {r : Record} {b : Parcel} {xs : List Pair}
    (h : chart.all (low r b) = true) (e : extra r b = true) (hxs : Checked xs) :
    Checked ((r,b)::xs) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hm
  · exact ⟨h,e⟩
  · exact hxs u hm
theorem noneLeft : Checked [] := by intro u hu;cases hu
theorem joinChecked {xs ys : List Pair} (hx : Checked xs) (hy : Checked ys) : Checked (xs++ys) := by
  intro u hu
  exact (List.mem_append.mp hu).elim (hx u) (hy u)
end C94.Temporal.Speed
