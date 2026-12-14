module
-- Extra checks linking the temporal menu to the virtual packet schedule.
public import C94.Link

@[expose] public section

namespace WU6
open C94 Classical C94.Cert C94.Temporal C94.Temporal.Num
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 150000
attribute [local irreducible] propL bL resL records
def window (p : Record) (lo hi w : F) :=
  (le p.y lo || le hi p.x || le w p.w)
def test (p : Record) : Bool :=
  Nat.blt p.a 342 && (!p.active || le (31,99) p.x) &&
  window p (19,399) (11,79) (3193,9999) &&
  window p (11,79) (19,79) (259,999) &&
  window p (19,79) (23,79) (49,99) &&
  window p (23,79) (1,2) (77,99)

theorem tested : records.flat.all test = true := by decide +kernel

structure Guard (t : ℝ) (r : RowParams) (a : Menu.Choice t r) : Prop where
  clean : r.anc ≠ some 342
  atLo : t < 31/100 → a = none
  w1 : 19/400 ≤ t → t < 11/80 → 3193/10000 ≤ r.w
  w2 : 11/80 ≤ t → t < 19/80 → 259/1000 ≤ r.w
  w3 : 19/80 ≤ t → t < 23/80 → 49/100 ≤ r.w
  w4 : 23/80 ≤ t → t < 1/3 → 77/100 ≤ r.w

lemma guards {p : Record} (hp : p ∈ records.flat) (hv : Valid p)
    {t : ℝ} {a : Menu.Choice t p.row} (hi : Inside p.row t)
    (hh : Cell.Related (which p hv) a) : Guard t p.row a := by
  have h := List.all_eq_true.mp tested p hp
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,window,le_val,Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨hl,ha⟩,h1⟩,h2⟩,h3⟩,h4⟩ := h
  have ht : val p.x < t ∧ t < val p.y := hi
  have calcWin (b c d : F) (htest : (val p.y ≤ val b ∨ val c ≤ val p.x) ∨ val d ≤ val p.w)
      (l : val b ≤ t) (u : t < val c) : val d ≤ p.row.w := by
    rcases htest with (h|h)|h
    · linarith [ht.2]
    · linarith [ht.1]
    · exact h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [Record.row]
    split
    · simp
    · exact fun h => (Nat.ne_of_lt hl) (Option.some.inj h)
  · intro ht'
    have hoff : p.active = false := by
      rcases ha with ha|ha
      · simpa using ha
      norm_num [val] at ha
      norm_num [val] at ht
      linarith
    rw [which,dite_eq_right (by simp [hoff])] at hh
    cases hh
    rfl
  · have h := calcWin _ _ _ h1
    norm_num [val] at h
    exact h
  · have h := calcWin _ _ _ h2
    norm_num [val] at h
    exact h
  · have h := calcWin _ _ _ h3
    norm_num [val] at h
    exact h
  · have h := calcWin _ _ _ h4
    norm_num [val] at h
    exact h

end
end WU6
