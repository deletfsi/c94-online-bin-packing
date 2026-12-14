module
-- Exact rational evaluation of the chronological surcharges.
public import C94.Rational

@[expose] public section

namespace C94.Temporal.Eval
open C94.Cert Num
set_option maxHeartbeats 1800000

abbrev Mark := ℚ × ℚ
def rates : List Mark := [
  (49/100,441/50000),(29/60,819/50000),(4773/10000,1197/50000),
  (47/100,1512/50000),(7/15,1701/50000),(11/24,2500/50000),
  (9/20,3100/50000),(69/160,4400/50000),(41/100,5750/50000),(753/2000,7950/50000)]
noncomputable def embed (b : Mark) : ℝ × ℝ := (b.1,b.2)
lemma grid_in (b : Mark) (h : b ∈ rates) : embed b ∈ Grid.markers := by
  simp only [rates,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [embed,Grid.markers]
lemma grid_out (b : ℝ × ℝ) (h : b ∈ Grid.markers) : ∃ a ∈ rates, embed a = b := by
  simp only [Grid.markers,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(49/100,441/50000),by simp [rates],by simp [embed]⟩
  · exact ⟨(29/60,819/50000),by simp [rates],by simp [embed]⟩
  · exact ⟨(4773/10000,1197/50000),by simp [rates],by simp [embed]⟩
  · exact ⟨(47/100,1512/50000),by simp [rates],by simp [embed]⟩
  · exact ⟨(7/15,1701/50000),by simp [rates],by simp [embed]⟩
  · exact ⟨(11/24,2500/50000),by simp [rates],by simp [embed]⟩
  · exact ⟨(9/20,3100/50000),by simp [rates],by simp [embed]⟩
  · exact ⟨(69/160,4400/50000),by simp [rates],by simp [embed]⟩
  · exact ⟨(41/100,5750/50000),by simp [rates],by simp [embed]⟩
  · exact ⟨(753/2000,7950/50000),by simp [rates],by simp [embed]⟩

def peak (f : Mark → ℚ) : List Mark → ℚ
  | [] => 0
  | a::l => max (f a) (peak f l)
lemma peak_le (f : Mark → ℚ) (l : List Mark) {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ a ∈ l, (f a : ℝ) ≤ v) : (peak f l:ℝ) ≤ v := by
  induction l with
  | nil => simpa [peak] using hv
  | cons a l ih =>
    rw [peak,Rat.cast_max]
    exact max_le (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

lemma le_peak (f : Mark → ℚ) {a : Mark} {l : List Mark} (ha : a ∈ l) :
    (f a:ℝ) ≤ (peak f l:ℝ) := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [peak,Rat.cast_max]
    rcases List.mem_cons.mp ha with rfl|hh
    · exact le_max_left _ _
    · exact le_trans (ih hh) (le_max_right _ _)

def bump (V : ℚ) (a : Mark) : ℚ := if 1 - a.1 < V then a.2 else 0
lemma bump_eq (V : ℚ) (a : Mark) : (bump V a:ℝ) = Grid.bump V (embed a) := by
  have he : 1 - a.1 < V ↔ (1:ℝ) - a.1 < V := by exact_mod_cast Iff.rfl
  simp only [bump,Grid.bump,embed,← he];split <;> simp
lemma bonus_eq {t : ℝ} {r : RowParams} (G : Grid t r) (hg : G.Q = Grid.markers) (V : ℚ) :
    (peak (bump V) rates:ℝ) = G.bonus V := by
  apply le_antisymm
  · apply peak_le _ _ (G.bonus_ge _)
    intro a ha
    rw [bump_eq]
    exact Finset.le_sup' (Grid.bump V) (show embed a ∈ G.Q by rw [hg];exact grid_in a ha)
  · apply Finset.sup'_le
    intro b hb
    rw [hg] at hb
    obtain ⟨a,ha,rfl⟩ := grid_out b hb
    rw [← bump_eq]
    exact le_peak _ ha

def fee (p : Record) (V : ℚ) : ℚ :=
  if 1/2 < V then
    (if 1 - middle p ≤ V then 1 else rat p.w + (if p.active then peak (bump V) rates else 0))
  else if V ≤ middle p then 1 - rat p.w else 1

lemma fee_eq (p : Record) (V : ℚ) :
    (fee p V:ℝ) = if 1/2 < (V:ℝ) then
      (if 1 - mid p.row ≤ (V:ℝ) then (1:ℝ) else
        p.row.w + (if p.active then (peak (bump V) rates:ℝ) else 0))
      else if (V:ℝ) ≤ mid p.row then 1 - p.row.w else 1 := by
  have h1 : 1/2 < V ↔ (1:ℝ)/2 < (V:ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ) (p := 1/2) (q := V)).symm
  have h2 : 1 - middle p ≤ V ↔ 1 - mid p.row ≤ (V:ℝ) := by
    rw [← middle_eq];exact_mod_cast Iff.rfl
  have h3 : V ≤ middle p ↔ (V:ℝ) ≤ mid p.row := by rw [← middle_eq,Rat.cast_le]
  simp only [fee,h1,h2,h3,apply_ite (fun x : ℚ => (x:ℝ)),Rat.cast_add,Rat.cast_zero,
    Rat.cast_one,Rat.cast_sub,rat_eq]
  rfl

lemma fee_none (p : Record) (ho : p.active = false) (V : ℚ) :
    (fee p V:ℝ) = chargeOf (mid p.row) p.row.w V := by
  simp [fee_eq,ho,chargeOf]

lemma fee_some (p : Record) (ho : p.active = true)
    (G : Grid (mid p.row) p.row) (hg : G.Q = Grid.markers) (V : ℚ) (a : ℕ) :
    (fee p V:ℝ) - (if (V:ℝ) ≤ mid p.row then (G.plan tbl tbl_WF).d a else 0)
       = bill (G.plan tbl tbl_WF) a V := by
  rw [fee_eq,ho,bonus_eq G hg]
  have ht : mid p.row < 1/2 := by
    obtain ⟨b,hb⟩ := G.ne
    exact (G.valid b hb).1.trans_le (G.valid b hb).2.2.1
  simp only [ite_true,bill,Grid.plan,Grid.positive]
  split_ifs <;> first | rfl | linarith
end C94.Temporal.Eval
