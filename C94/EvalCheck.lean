module
-- One executable check of the connection between menus and branch certificates.
public import C94.EvalPrice

@[expose] public section

namespace C94.Temporal.Eval
open C94.Cert Num Reduced
set_option maxHeartbeats 1300000
attribute [local irreducible] propL bL resL records

def single (b : Bound) (s h : ℚ) : Bool :=
  let g := (scale:ℚ)*h - (b.density:ℚ)*s
  decide (0 ≤ s) && (decide (g ≤ 0) ||
   b.options.any fun e => decide (g ≤ (e.2.2:ℚ)) && decide (raw (e.1,e.2.1) ≤ s))

def fits (b : Bound) (z : Proxy) : Prop :=
  0 ≤ z.1 ∧ (profit b.density z ≤ 0 ∨ ∃ e ∈ b.options, superior b.density e z)
lemma single_sound (b : Bound) (s h : ℚ) (hc : single b s h = true) :
    fits b (s,h) := by
  simp only [single,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,List.any_eq_true] at hc
  refine ⟨Rat.cast_nonneg.mpr hc.1,?_⟩
  rcases hc.2 with ho|⟨e,he,hg,hs⟩
  · left;unfold profit;dsimp;exact_mod_cast ho
  · right;refine ⟨e,he,?_,?_⟩
    · change (e.1:ℝ)/e.2.1 ≤ (s:ℝ)
      have hreal := (Rat.cast_le (K := ℝ)).mpr hs
      simpa only [raw,Rat.cast_div,Rat.cast_natCast] using hreal
    · unfold profit;dsimp;exact_mod_cast hg

def hugeCheck (p : Record) (b : Bound) : Bool :=
  single b (1/2) (rat p.w) &&
    (if p.active then rates.all fun a => single b (1-a.1) (rat p.w+a.2) else true)

lemma huge_sound (p : Record) (hv : Valid p) (b : Bound) (hc : hugeCheck p b = true)
    (z : Proxy) (hz : z ∈ Menu.huge (which p hv)) : fits b z := by
  rw [hugeCheck,Bool.and_eq_true] at hc
  rw [Menu.huge.eq_def,Finset.mem_insert] at hz
  rcases hz with rfl|hz
  · have h := single_sound _ _ _ hc.1
    simp only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,rat_eq] at h
    exact h
  · unfold which at hz
    by_cases ho : p.active = true
    · rw [dite_eq_left ho] at hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨r,hr,rfl⟩ := grid_out a ha
      have hh := hc.2
      rw [ite_eq_left ho] at hh
      have hh' := single_sound _ _ _ (List.all_eq_true.mp hh r hr)
      simp only [Rat.cast_sub,Rat.cast_one,Rat.cast_add,rat_eq] at hh'
      exact hh'
    · rw [dite_eq_right ho] at hz
      exact (Finset.notMem_empty _ hz).elim

structure Unit where
  size : ℚ
  price : Record → ℚ
  high : Record → Bound → Bool

def prepare (j : ℕ) : Unit :=
  let lo := bd j
  let hi := ub j
  if j ≤ 342 then
    let d := rat (portion j)
    ⟨lo,fun p => if lo < middle p ∧ middle p ≤ hi then rat p.u else
      if p.a = j then anchorBase p j else
      ((1-d) * fee p hi + d * fee p (2*hi)) / (1+d),
      fun p b => (if lo < middle p ∧ middle p ≤ hi then single b (rat p.x) (rat p.v) else true) &&
         (if p.a = j then single b (splitAt p j) (anchorBase p j+beta p j) else true)⟩
  else
    let l := items j
    let den := weighted l Nat.cast
    ⟨lo,fun p => total l (fun i => i*hi) p / den,fun _ _ => true⟩

def testUnit (p : Record) (b : Parcel) (z : Unit) : Bool :=
  let h := z.price p
  single b.whole z.size h &&
      (if z.size < middle p then single b.gap z.size h else true) && z.high p b.whole

def units : List Unit := (List.range' 2 982).map prepare
def check (p : Record) (b : Parcel) : Bool :=
  let density := rho p * (scale:ℚ)
  decide (p.y = b.y) && decide (density ≤ (b.whole.density:ℚ)) &&
    decide (density ≤ (b.gap.density:ℚ)) && hugeCheck p b.whole &&
    units.all (testUnit p b)

def pairs : List Record → List Parcel → Bool
  | [],[] => true
  | p::ps,b::bs => check p b && pairs ps bs
  | _,_ => false

end C94.Temporal.Eval
