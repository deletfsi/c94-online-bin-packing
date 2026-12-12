-- Modified for the 3,000-row C94 v1 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.PriceSums

@[expose] public section
namespace C94.Cert
set_option Elab.async false
set_option maxRecDepth 200000
open Classical Finset

/-! ## Section 3B: Blocked SweepInv & PQ Charge Soundness -/

def flatCls (blocks : List (Nat × List ClassSt)) : List ClassSt :=
  blocks.flatMap (·.2)

def sameClsMeta (c₁ c₂ : ClassSt) : Prop :=
  c₁.j = c₂.j ∧ c₁.bjn = c₂.bjn ∧ c₁.bjd = c₂.bjd ∧
  c₁.ubn = c₂.ubn ∧ c₁.ubd = c₂.ubd ∧ c₁.dn = c₂.dn ∧ c₁.dd = c₂.dd ∧ c₁.M = c₂.M

lemma sameClsMeta_refl (c : ClassSt) : sameClsMeta c c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma sameClsMeta_trans {a b c : ClassSt} (h1 : sameClsMeta a b) (h2 : sameClsMeta b c) :
    sameClsMeta a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
   h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1,
   h1.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2⟩

def sameSkeleton (b₁ b₂ : List (Nat × List ClassSt)) : Prop :=
  List.Forall₂ (fun p₁ p₂ => p₁.1 = p₂.1 ∧ List.Forall₂ sameClsMeta p₁.2 p₂.2) b₁ b₂

lemma sameSkeleton_refl (b : List (Nat × List ClassSt)) : sameSkeleton b b := by
  induction b with
  | nil => exact List.Forall₂.nil
  | cons p rest ih =>
    refine List.Forall₂.cons ⟨rfl, ?_⟩ ih
    clear ih
    induction p.2 with
    | nil => exact List.Forall₂.nil
    | cons c cs ih' => exact List.Forall₂.cons (sameClsMeta_refl c) ih'

lemma forall₂_mem_right {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ y ∈ l₂, ∃ x ∈ l₁, R x y
  | [], [], _, _, hy => by simp at hy
  | _ :: _, _ :: _, List.Forall₂.cons h0 hs, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy'
    · exact ⟨_, List.mem_cons_self, h0⟩
    · obtain ⟨x, hx, hrx⟩ := forall₂_mem_right hs y hy'
      exact ⟨x, List.mem_cons_of_mem _ hx, hrx⟩

lemma forall₂_append_self {α β : Type*} {R : α → β → Prop} {a₁ : List α} {b₁ : List β}
    (h1 : List.Forall₂ R a₁ b₁) {a₂ : List α} {b₂ : List β} (h2 : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h1 with
  | nil => exact h2
  | cons h0 _ ih => exact List.Forall₂.cons h0 ih

lemma forall₂_meta_trans {a b c : List ClassSt}
    (h1 : List.Forall₂ sameClsMeta a b) (h2 : List.Forall₂ sameClsMeta b c) :
    List.Forall₂ sameClsMeta a c := by
  induction h1 generalizing c with
  | nil => cases h2; exact List.Forall₂.nil
  | cons h0 _ ih =>
    cases h2 with
    | cons h0' h2' => exact List.Forall₂.cons (sameClsMeta_trans h0 h0') (ih h2')

lemma sameSkeleton_trans {a b c : List (Nat × List ClassSt)}
    (h1 : sameSkeleton a b) (h2 : sameSkeleton b c) : sameSkeleton a c := by
  induction h1 generalizing c with
  | nil => cases h2; exact List.Forall₂.nil
  | cons h0 _ ih =>
    cases h2 with
    | cons h0' h2' =>
      exact List.Forall₂.cons ⟨h0.1.trans h0'.1, forall₂_meta_trans h0.2 h0'.2⟩ (ih h2')

lemma sameSkeleton_flatCls_forall {b₁ b₂ : List (Nat × List ClassSt)}
    (h : sameSkeleton b₁ b₂) : List.Forall₂ sameClsMeta (flatCls b₁) (flatCls b₂) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons h0 _ ih => exact forall₂_append_self h0.2 ih

lemma flatCls_j_map_eq {b₁ b₂ : List (Nat × List ClassSt)} (h : sameSkeleton b₁ b₂) :
    (flatCls b₁).map (·.j) = (flatCls b₂).map (·.j) := by
  have aux : ∀ l₁ l₂, List.Forall₂ sameClsMeta l₁ l₂ → l₁.map (·.j) = l₂.map (·.j) := by
    intro l₁ l₂ hf
    induction hf with
    | nil => rfl
    | cons h0 _ ih => simp only [List.map_cons, h0.1, ih]
  exact aux _ _ (sameSkeleton_flatCls_forall h)

def BlocksSplitInv (blocks : List (Nat × List ClassSt)) : Prop :=
  ∀ pre minJ cs post, blocks = pre ++ (minJ, cs) :: post →
    cs ≠ [] ∧ (∀ c ∈ cs, minJ ≤ c.j) ∧ (∀ p ∈ post, ∀ c ∈ p.2, c.j < minJ)

lemma splitBlocksAux_flatMap : ∀ n (cur xs : List ClassSt),
    flatCls (splitBlocksAux n cur xs) = cur.reverse ++ xs
  | _, [], [] => by simp [splitBlocksAux, flatCls]
  | _, c :: cur, [] => by simp [splitBlocksAux, flatCls]
  | 0, c :: cur, c' :: rest => by
    have ih := splitBlocksAux_flatMap 29 [c'] rest
    simp only [splitBlocksAux, flatCls] at ih ⊢
    simpa [List.flatMap_cons] using ih
  | 0, [], c :: rest => by
    have ih := splitBlocksAux_flatMap 29 [c] rest
    simpa [splitBlocksAux, flatCls] using ih
  | n + 1, cur, c :: rest => by
    have ih := splitBlocksAux_flatMap n (c :: cur) rest
    simp only [splitBlocksAux, List.reverse_cons, List.append_assoc, List.singleton_append] at ih ⊢
    exact ih

lemma splitBlocksAux_splitInv : ∀ n (cur xs : List ClassSt),
    (∀ a ∈ cur, ∀ b ∈ xs, b.j < a.j) →
    (match cur with | [] => True | h :: _ => ∀ a ∈ cur, h.j ≤ a.j) →
    ((cur.reverse ++ xs).map (·.j)).Pairwise (· > ·) →
    BlocksSplitInv (splitBlocksAux n cur xs)
  | _, [], [], _, _, _ => by
    intro pre minJ cs post heq
    simp only [splitBlocksAux] at heq
    have := congrArg List.length heq
    simp at this
  | _, c :: cur, [], _, hcur, _ => by
    intro pre minJ cs post heq
    simp only [splitBlocksAux] at heq
    rcases pre with _ | ⟨a, pre'⟩
    · simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      refine ⟨by simp, fun x hx => ?_, fun p hp => by simp at hp⟩
      rw [List.mem_reverse] at hx
      exact hcur x hx
    · simp only [List.cons_append, List.cons.injEq] at heq
      cases pre' <;> simp at heq
  | 0, c :: cur, c' :: rest, hlt, hcur, hp => by
    have hp' : ((c' :: rest).map (·.j)).Pairwise (· > ·) := by
      rw [List.map_append, List.pairwise_append] at hp
      exact hp.2.1
    have hp'' : ∀ y ∈ rest.map (·.j), c'.j > y := by
      have h0 := hp'
      rw [List.map_cons, List.pairwise_cons] at h0
      exact h0.1
    have hrest_lt : ∀ a ∈ [c'], ∀ b ∈ rest, b.j < a.j := by
      intro a ha b hb
      simp only [List.mem_singleton] at ha; subst ha
      exact hp'' b.j (List.mem_map_of_mem hb)
    have ih := splitBlocksAux_splitInv 29 [c'] rest hrest_lt (fun a ha => by simp at ha; subst ha; exact le_rfl) (by simpa using hp')
    intro pre minJ cs post heq
    simp only [splitBlocksAux] at heq
    rcases pre with _ | ⟨a, pre'⟩
    · simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      refine ⟨by simp, fun x hx => hcur x (List.mem_reverse.1 hx), fun p hp_mem x hx => ?_⟩
      have hx' : x ∈ flatCls (splitBlocksAux 29 [c'] rest) := List.mem_flatMap.2 ⟨p, hp_mem, hx⟩
      rw [splitBlocksAux_flatMap] at hx'
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hx'
      exact hlt c (by simp) x hx'
    · simp only [List.cons_append, List.cons.injEq] at heq
      exact ih pre' minJ cs post heq.2
  | 0, [], c :: rest, _, _, hp => by
    have hrest_lt : ∀ a ∈ [c], ∀ b ∈ rest, b.j < a.j := by
      simp only [List.reverse_nil, List.nil_append, List.map_cons, List.pairwise_cons] at hp
      intro a ha b hb
      simp only [List.mem_singleton] at ha; subst ha
      exact hp.1 b.j (List.mem_map_of_mem hb)
    have ih := splitBlocksAux_splitInv 29 [c] rest hrest_lt (fun a ha => by simp at ha; subst ha; exact le_rfl)
      (by simp only [List.reverse_nil, List.nil_append] at hp; simpa using hp)
    simpa [splitBlocksAux] using ih
  | n + 1, cur, c :: rest, hlt, hcur, hp => by
    have hp_rest : (rest.map (·.j)).Pairwise (· > ·) := by
      have hp1 := hp
      rw [List.map_append, List.pairwise_append] at hp1
      have hp2 := hp1.2.1
      rw [List.map_cons, List.pairwise_cons] at hp2
      exact hp2.2
    have hc_lt_cur : ∀ a ∈ cur, c.j < a.j := fun a ha => hlt a ha c (by simp)
    have hrest_lt_c : ∀ b ∈ rest, b.j < c.j := by
      rw [List.map_append, List.pairwise_append] at hp
      have hp2 := hp.2.1
      rw [List.map_cons, List.pairwise_cons] at hp2
      intro b hb; exact hp2.1 b.j (List.mem_map_of_mem hb)
    have hlt' : ∀ a ∈ c :: cur, ∀ b ∈ rest, b.j < a.j := by
      intro a ha b hb
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact hrest_lt_c b hb
      · exact hlt a ha' b (by simp [hb])
    have hcur' : ∀ a ∈ c :: cur, c.j ≤ a.j := by
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact le_rfl
      · exact Nat.le_of_lt (hc_lt_cur a ha')
    have hp' : (((c :: cur).reverse ++ rest).map (·.j)).Pairwise (· > ·) := by
      simpa [List.reverse_cons, List.append_assoc] using hp
    simpa [splitBlocksAux] using splitBlocksAux_splitInv n (c :: cur) rest hlt' hcur' hp'

lemma sameSkeleton_blocksSplitInv_aux : ∀ {b₁ b₂ : List (Nat × List ClassSt)},
    sameSkeleton b₁ b₂ → BlocksSplitInv b₁ → BlocksSplitInv b₂
  | [], [], _, _ => fun pre _ _ _ heq => by cases pre <;> simp at heq
  | (m₁, cs₁) :: r₁, (m₂, cs₂) :: r₂, List.Forall₂.cons ⟨hm, hcs⟩ hs, hb => by
    intro pre₂ minJ cs' post₂ heq
    rcases pre₂ with _ | ⟨p0, pre₂'⟩
    · simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      have hs1 := hb [] m₁ cs₁ r₁ rfl
      dsimp only at hm
      refine ⟨?_, fun c hc => ?_, fun p hp c hc => ?_⟩
      · intro hnil; rw [hnil] at hcs; cases hcs; exact hs1.1 rfl
      · obtain ⟨c₁, hc₁, hcmeta⟩ := forall₂_mem_right hcs c hc
        rw [← hcmeta.1, ← hm]; exact hs1.2.1 c₁ hc₁
      · obtain ⟨p₁, hp₁, hpm⟩ := forall₂_mem_right hs p hp
        obtain ⟨c₁, hc₁, hcmeta⟩ := forall₂_mem_right hpm.2 c hc
        rw [← hcmeta.1, ← hm]; exact hs1.2.2 p₁ hp₁ c₁ hc₁
    · simp only [List.cons_append, List.cons.injEq] at heq
      have hb' : BlocksSplitInv r₁ := fun pre m cs post h =>
        hb ((m₁, cs₁) :: pre) m cs post (by simp [h])
      exact sameSkeleton_blocksSplitInv_aux hs hb' pre₂' minJ cs' post₂ heq.2

lemma sameSkeleton_blocksSplitInv {b₁ b₂ : List (Nat × List ClassSt)}
    (hs : sameSkeleton b₁ b₂) (hb : BlocksSplitInv b₁) : BlocksSplitInv b₂ :=
  sameSkeleton_blocksSplitInv_aux hs hb

def evSum (j : Nat) (isSub : Bool) : List EvItem → Nat
  | [] => 0
  | ev :: rest => (if Nat.beq ev.j j && Bool.beq ev.isSub isSub then ev.s else 0) + evSum j isSub rest

lemma evSum_append (j : Nat) (isSub : Bool) : ∀ a b : List EvItem,
    evSum j isSub (a ++ b) = evSum j isSub a + evSum j isSub b
  | [], _ => by simp [evSum]
  | ev :: a, b => by
    simp only [List.cons_append, evSum, evSum_append j isSub a b]
    omega

lemma evSum_perm (j : Nat) (isSub : Bool) {a b : List EvItem} (h : a.Perm b) :
    evSum j isSub a = evSum j isSub b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [evSum, ih]
  | swap x y l => simp only [evSum]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma evSum_eq_zero_of_forall (j : Nat) (isSub : Bool) : ∀ l : List EvItem,
    (∀ ev ∈ l, ev.j ≠ j) → evSum j isSub l = 0
  | [], _ => rfl
  | ev :: l, h => by
    have hne := nat_beq_false (h ev (by simp))
    simp [evSum, hne, evSum_eq_zero_of_forall j isSub l (fun ev' hev' => h ev' (by simp [hev']))]

def initClassValid (c : ClassSt) : Prop :=
  2 ≤ c.j ∧ c.j ≤ 983 ∧
  (c.bjn, c.bjd) = bL.getD c.j (0, 1) ∧
  (c.ubn, c.ubd) = bL.getD (c.j - 1) (0, 1) ∧
  c.M = (classRow c.j).2.foldl (fun acc e => acc + e.1 * e.2.2.2) 0 ∧
  0 < c.M ∧
  (c.j ≤ 342 → c.dd = (classRow c.j).1 ∧ c.dn = dNumOfItems (classRow c.j).2 ∧
    0 < c.dd ∧ c.dn ≤ c.dd) ∧
  (342 < c.j → c.dn = 0 ∧ c.dd = 1)

def initTinyValid (c : ClassSt) : Prop :=
  c.j = 984 ∧ c.M = (classRow 984).1 ∧ 0 < c.M

def SweepInv (st : SweepState) (done todo : List EvItem) : Prop :=
  sameSkeleton initSweepState.blocks st.blocks ∧
  sameClsMeta initSweepState.tiny st.tiny ∧
  (done ++ todo).Perm (canonEvs.map (·.1)) ∧
  bpsNondecr todo = true ∧
  (∀ e ∈ done ++ todo, 0 < e.bpd ∧ e.bpn ≤ e.bpd) ∧
  (∀ c ∈ flatCls st.blocks,
    c.P = evSum c.j true (canonEvs.map (·.1)) + evSum c.j false done ∧
    c.Q + evSum c.j true done =
      evSum c.j true (canonEvs.map (·.1)) + evSum c.j false (canonEvs.map (·.1))) ∧
  st.tiny.P = evSum 984 true (canonEvs.map (·.1)) + evSum 984 false done ∧
  st.tiny.Q + evSum 984 true done =
    evSum 984 true (canonEvs.map (·.1)) + evSum 984 false (canonEvs.map (·.1))


end C94.Cert
