module
public import Discount
public import Upgrade

@[expose] public section

namespace WUChannel
open Classical C94 C94.Cert
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

structure Memory where
  front : List Item
  closed : BinList
  rest : List Item

def shown : List Item → BinList
  | [] => []
  | a::xs => [a::xs]

def init : Memory := ⟨[],[],[]⟩
def showBins (s : Memory) : BinList := (shown s.front ++ s.closed) ++ WU6.G.packing s.rest
lemma extra (p : BinList) (x : Item) : NoReloc p ([x] :: p) x :=
  Or.inl (show ([[x]]++p).Perm (p++[[x]]) from List.perm_append_comm)

lemma prepend {p q : BinList} {x : Item} (side : BinList) (h : NoReloc p q x) :
    NoReloc (side++p) (side++q) x := by
  rcases h with h|⟨a,b,c,d,rfl,hp,hd⟩
  · left;rw [List.append_assoc];exact h.append_left _
  · right;refine ⟨side++a,b,c,d,?_,?_,hd⟩
    · rw [List.append_assoc]
    · rw [List.append_assoc];exact hp.append_left _

lemma per_item {u v : Item → ℝ} (h : ∀ x, u x ≤ v x) (b : List Item) :
    weightOf u b ≤ weightOf v b := by
  induction b with
  | nil => exact le_rfl
  | cons x b ih => rw [sum_cons,sum_cons];exact add_le_add (h x) ih

namespace Slots
def H (x : Item) := 1/2 < x.size ∧ x.size ≤ 91/160
def A (x : Item) := WU6.accepts false x
def L (x : Item) := WU6.accepts true x
lemma Asize (x : Item) (h : A x) : x.size ≤ 23/160 := by
  have he := h.2
  norm_num [WU6.size,WU6.units] at he
  linarith
lemma Lsize (x : Item) (h : L x) : x.size ≤ 1/2 := by
  have he := h.2
  norm_num [WU6.size,WU6.units] at he
  linarith

def Pays (w : Item → ℝ) :=
  (∀ x, H x → limit/2 ≤ w x) ∧ (∀ x, A x → 98/1000 ≤ w x)

open C94.Temporal.Reduced
theorem backing (hc : Coverage packets) (I : List Item) :
    ∃ w, fitsPrice w ∧ (∀ x, 0 ≤ w x) ∧ Pays w ∧
       (WU6.G.cost I:ℝ) + (16519227:ℝ)/12500000 * WU6.count I ≤ weightOf w I + 7964 := by
  obtain ⟨w,lo,he,hs,ha,hp⟩ := WU6.backing hc (WU6.finalState c94 I).input
  have hh := WU6.net c94 I he
  refine ⟨raise w,upgrade hp,raised_nonneg _,⟨fun _ h => raised_huge _ h.1,
    fun x h => le_trans (le_trans hs (he.2.1 false x h)) (raised _ x)⟩,?_⟩
  rw [WU6.G,WU6.num_bins]
  unfold WU6.gain at hh
  linarith only [ha,hh,per_item (raised w) I]
end Slots
end
end WUChannel
