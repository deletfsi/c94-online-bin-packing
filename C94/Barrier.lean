module
-- 2026-12-13. Pool census fragments adapted from Will Kirschenman (Apache-2.0).
public import C94.Accounting
public import C94.History

@[expose] public section


/-! A potential on the actual deterministic, irrevocable machine.
For one ordinary pool, count every X paired to a sufficiently small positive
with +d and every matched Y with -g. It cannot increase while a Y waits.
The result is a statement about every prefix of every run. -/
namespace C94.Barrier
open Classical Finset
noncomputable section
structure Rule where
  sel : Kind → Bool
  single : ∀ j b, sel (.single j b) = false
  pair : ∀ j b, sel (.pair j b) = false
  t : ℝ
  q : ℝ
  d : ℝ
  g : ℝ
  tq : t < q
  qh : q ≤ 1/2
  q3 : 1/3 < q
  dn : 0 ≤ d
  gn : 0 ≤ g

variable (p : Rule) {τ : Table} {s : State}

/-- Classify only the negative side. -/
def side (n P : Cont) : ℝ :=
  if p.sel n.kind then
    if n.res ≤ p.t then (if P.res ≤ 1-p.q then p.d else 0)
    else if n.res ≤ p.q then -p.g else 0
  else 0

def score (B : Bin) : ℝ := match B.partner with
  | none => 0
  | some c => if 1/2 < B.main.res then side p c B.main else side p B.main c

def value (s : State) : ℝ := (s.bins.map (score p)).sum

def waitY (s : State) : Prop :=
  ∃ Y ∈ s.bins, Y.partner = none ∧ p.sel Y.main.kind = true ∧
                     p.t < Y.main.res ∧ Y.main.res ≤ p.q

def cap (s : State) : ℝ := if waitY p s then 0 else p.d

theorem cap_nn (s : State) : 0 ≤ cap p s := by
  unfold cap; split
  · exact le_rfl
  · exact p.dn

lemma side_cap {n P : Cont} (h : waitY p s → p.sel n.kind = true →
    n.res ≤ p.t → P.res ≤ 1-p.q → False) : side p n P ≤ cap p s := by
  unfold side
  split_ifs with hn hx hp hy
  · unfold cap
    split
    · rename_i hw; exact (h hw hn hx hp).elim
    · exact le_rfl
  · exact cap_nn p s
  · exact le_trans (neg_nonpos.mpr p.gn) (cap_nn p s)
  · exact cap_nn p s
  · exact cap_nn p s

def Advance (s s' : State) : Prop := value p s' ≤ value p s + cap p s

theorem Advance.copy {p : Rule} {a b c : State} (h : Advance p a b)
    (he : c.bins = b.bins) : Advance p a c := by unfold Advance value at *; rw [he]; exact h

lemma opening (s : State) (c : Cont) : Advance p s (s.openBin c) := by
  simpa [Advance, value, State.openBin, score] using
    (le_add_of_nonneg_right (a := (s.bins.map (score p)).sum) (cap_nn p s))

lemma modify (h : Inv τ s) {B : Bin} (hB : B ∈ s.bins) (f : Bin → Bin)
    (hb : score p (f B) ≤ score p B + cap p s) : Advance p s (s.modBin B.id f) := by
  obtain ⟨a,b,ha,hb',-⟩ := split_of_mem h.nodup hB f
  unfold Advance value
  rw [hb',ha]
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  linarith only [hb]

lemma addAt (h : Inv τ s) {e : Bin × Slot × Cont} (he : e ∈ s.slots)
    (x : Item) (k : Kind → Kind) (hk : p.sel (k e.2.2.kind) = p.sel e.2.2.kind) :
    Advance p s (s.addAt e.1 e.2.1 x k) := by
  obtain ⟨B,hB,he'⟩ := List.mem_flatMap.mp he
  unfold Bin.slotList at he'
  rcases List.mem_cons.mp he' with rfl | he'
  · apply modify p h hB
    change p.sel (k B.main.kind) = p.sel B.main.kind at hk
    simp only [score, Bin.upd, side, Cont.add, hk]
    exact le_add_of_nonneg_right (cap_nn p s)
  · cases hP : B.partner with
    | none => rw [hP] at he'; simp at he'
    | some c =>
      rw [hP] at he'; simp at he'; subst he'
      apply modify p h hB
      change p.sel (k c.kind) = p.sel c.kind at hk
      simp only [score, Bin.upd, side, Cont.add, hP, Option.map_some, hk]
      exact le_add_of_nonneg_right (cap_nn p s)

lemma regular (c : Cont) : p.sel c.mkRegular.kind = p.sel c.kind ∧
    c.mkRegular.res = c.res := by
  unfold Cont.mkRegular; split <;> simp_all [p.single]

lemma joinN (h : Inv τ s) (hs : SepInv s) {B : Bin} (hB : B ∈ s.bins)
    (hl : B.partner = none) (hp : 1/2 < B.main.res) (c : Cont) :
    Advance p s (s.join B c) := by
  apply modify p h hB
  simp only [score,hl,(regular p B.main).2,hp,ite_true,zero_add]
  apply side_cap p
  rintro ⟨Y,hY,hyl,-,_,hle⟩ _ _ hfit
  rw [(regular p B.main).2] at hfit
  have := hs B hB Y hY hl hyl hp (not_lt.mpr (hle.trans p.qh))
  linarith

lemma joinP (h : Inv τ s) {B : Bin} (hB : B ∈ s.bins)
    (hl : B.partner = none) (hn : ¬1/2 < B.main.res) (c : Cont)
    (hmax : ∀ Y ∈ s.bins, Y.partner = none → p.sel Y.main.kind = true →
      Y.main.res ≤ p.q → Y.main.res + c.res ≤ 1 →
      p.sel B.main.kind = true → Y.main.res ≤ B.main.res) :
    Advance p s (s.join B c) := by
  apply modify p h hB
  simp only [score,hl,(regular p B.main).2,ite_eq_right hn,zero_add]
  apply side_cap p
  rintro ⟨Y,hY,hyl,hy,hy',hle⟩ hm hx hfit
  rw [(regular p B.main).1] at hm
  rw [(regular p B.main).2] at hx
  have := hmax Y hY hyl hy hle (by linarith) hm
  linarith

lemma noTemp {c : Cont} (hc : p.sel c.kind = true) : ¬c.isTemp := by
  rintro ⟨j,h⟩
  rw [h,p.single] at hc
  contradiction

lemma huge (h : Inv τ s) (x : Item) : Advance p s (stepHuge s x) := by
  unfold stepHuge; split
  · rename_i B hB
    obtain ⟨hm,hl,hn,-⟩ := mem_fitLone.mp (mem_of_argmax hB)
    apply joinP p h hm hl (fun a => Bool.false_ne_true (hn.mp a))
    intro Y hY hy _ hle hfit _
    apply List.le_of_mem_argmax _ hB
    exact mem_fitLone.mpr ⟨hY,hy,iff_false_of (not_lt.mpr (hle.trans p.qh)),hfit⟩
  · exact opening p _ _

lemma pos (h : Inv τ s) (c : Cont) : Advance p s (placePos s c) := by
  unfold placePos; split
  · rename_i B hB
    obtain ⟨hm,hl,hn,-⟩ := mem_fitLone.mp (List.mem_filter.mp (mem_of_argmax hB)).1
    apply joinP p h hm hl (fun a => Bool.false_ne_true (hn.mp a))
    intro Y hY hy hc hle hfit _
    apply List.le_of_mem_argmax _ hB
    exact List.mem_filter.mpr ⟨mem_fitLone.mpr ⟨hY,hy,iff_false_of
      (not_lt.mpr (hle.trans p.qh)),hfit⟩,decide_eq_true (noTemp p hc)⟩
  · split
    · rename_i B hB
      have ht := List.mem_filter.mp (mem_of_argmax hB)
      obtain ⟨hm,hl,hn,-⟩ := mem_fitLone.mp ht.1
      apply joinP p h hm hl (fun a => Bool.false_ne_true (hn.mp a))
      intro _ _ _ _ _ _ hc
      exact (noTemp p hc (of_decide_eq_true ht.2)).elim
    · exact opening p _ _


lemma neg (hτ : τ.WF) (h : Inv τ s) (hs : SepInv s) (c : Cont) :
    Advance p s (placeNeg τ s c) := by
  unfold placeNeg; split
  · rename_i B hB
    obtain ⟨hm,hl,hp,-⟩ := mem_fitLone.mp (mem_of_head? hB)
    exact joinN p h hs hm hl (hp.mpr rfl) c
  · split
    · rename_i B hB
      have hmem := List.mem_filter.mp (mem_of_argmax hB)
      obtain ⟨hl,j,hk,-⟩ := of_decide_eq_true hmem.2
      have hok := (h.ok B hmem.1).1
      unfold ContOK at hok
      rw [hk] at hok
      obtain ⟨hj2,hjL,x,-,hr,hx,-⟩ := hok
      have hv : 2/3 < B.main.res + τ.ub j := by
        linarith [hτ.large_lo j hj2 hjL,hτ.large_ub_gt hj2 hjL]
      have hp : 1/2 < B.main.res + τ.ub j := by linarith
      simp only [hk]
      apply Advance.copy (b := s.promoteJoin τ B j c) _ rfl
      apply modify p h hmem.1
      simp only [score,hl,hp,ite_true,zero_add]
      apply side_cap p
      intro _ _ _ hfit
      simp only at hfit
      linarith [p.q3]
    · exact opening p _ _

lemma ordinary (hτ : τ.WF) (h : Inv τ s) (hs : SepInv s) (c : Cont) :
    Advance p s (placeOrd τ s c) := by
  unfold placeOrd; split_ifs
  · exact pos p h c
  · exact neg p hτ h hs c

lemma large (hτ : τ.WF) (h : Inv τ s) (hs : SepInv s)
    {j : ℕ} (hj2 : 2 ≤ j) (hjL : j ≤ τ.L) {x : Item} (hx : τ.b j < x.size) :
    Advance p s (stepLarge τ s j x) := by
  unfold stepLarge
  split
  · rename_i e he
    have hm := List.mem_filter.mp (mem_of_argmax he)
    have hk := of_decide_eq_true hm.2
    apply addAt p h hm.1
    simp only [hk,p.pair]
  · split_ifs
    · split
      · rename_i B hB
        obtain ⟨hm,hl,hp,-⟩ := mem_fitLone.mp (mem_of_argmax hB)
        exact (joinN p h hs hm hl (hp.mpr rfl) ⟨Kind.single j false,x.size,[x],s.time⟩).copy rfl
      · exact (opening p s ⟨Kind.single j true,x.size,[x],s.time⟩).copy rfl
    · split
      · rename_i B hB
        obtain ⟨hm,hl,hn,-⟩ := mem_fitLone.mp (mem_of_head? hB)
        apply Advance.copy (b := s.join B ⟨Kind.pair j true,x.size + τ.ub j,[x],s.time⟩) _ rfl
        apply modify p h hm
        have hn' : ¬1/2 < B.main.res := fun a => Bool.false_ne_true (hn.mp a)
        simp only [score,hl,(regular p B.main).2,ite_eq_right hn',zero_add]
        apply side_cap p
        intro _ _ _ hfit
        simp only at hfit
        linarith [hτ.large_lo j hj2 hjL,hτ.large_ub_gt hj2 hjL,p.q3]
      · split
        · rename_i B hB
          have hm := List.mem_filter.mp (mem_of_argmax hB)
          obtain ⟨hl,_⟩ := of_decide_eq_true hm.2
          apply Advance.copy (b := s.inplace B j (x.size+τ.ub j) x) _ rfl
          apply modify p h hm.1
          simpa [score,hl] using cap_nn p s
        · exact (opening p s ⟨Kind.pair j true,x.size + τ.ub j,[x],s.time⟩).copy rfl

lemma small (hτ : τ.WF) (h : Inv τ s) (hs : SepInv s) (j : ℕ) (x : Item) :
    Advance p s (stepSmall τ s j x) := by
  unfold stepSmall
  split
  · rename_i a ha; exact addAt p h (List.mem_of_find?_eq_some ha) x id rfl
  · exact (ordinary p hτ h hs (smallC τ s j x)).copy rfl

lemma tiny (hτ : τ.WF) (h : Inv τ s) (hs : SepInv s) (k : ℕ) (x : Item) :
    Advance p s (stepTiny τ s k x) := by
  unfold stepTiny
  split
  · rename_i a ha; exact addAt p h (List.mem_of_find?_eq_some ha) x id rfl
  · exact (ordinary p hτ h hs (tinyC τ s k x)).copy rfl

theorem singleStep (hτ : τ.WF) (h : Inv τ s) (hs : SepInv s) (x : Item) :
    Advance p s (step τ s x) := by
  refine Advance.copy (b := dispatch τ s x) ?_ rfl
  unfold dispatch
  split_ifs with h1 h2 h3
  · exact huge p h x
  · obtain ⟨hj2,-,hb,-⟩ := hτ.cls_spec h2 (not_lt.mp h1)
    exact large p hτ h hs hj2 h3 hb
  · exact small p hτ h hs _ x
  · exact tiny p hτ h hs _ x

/-- The bound for a nonempty waiting queue is checked on the actual machine. -/
theorem waiting (τ : Table) (hτ : τ.WF) (I : List Item) (x : Item)
    (hw : waitY p ((v4 τ hτ).run I)) :
    value p ((v4 τ hτ).run (I ++ [x])) ≤ value p ((v4 τ hτ).run I) := by
  have h := singleStep p hτ ((v4 τ hτ).inv_run I) (v4_sep τ hτ I) x
  unfold Advance at h
  rw [show cap p ((v4 τ hτ).run I) = 0 from ite_eq_left hw,add_zero] at h
  rw [OnlineAlg.run_append_single]
  exact h

/-- When no marker is waiting, forgetting who matched X only increases the score. -/
def token (r : ℝ) : ℝ :=
  if r ≤ p.t then p.d else if r ≤ p.q then -p.g else 0

def tokenV (v : Cont × Bool) : ℝ := if p.sel v.1.kind then token p v.1.res else 0

lemma side_le (n P : Cont) : side p n P ≤ tokenV p (n,false) := by
  simp only [side,tokenV,token]
  split_ifs <;> first | exact le_rfl | exact p.dn

lemma tokenPos (P : Cont) (hp : 1/2 < P.res) : tokenV p (P,false) = 0 := by
  simp [tokenV,token, show ¬P.res ≤ p.t by linarith [p.tq,p.qh],
    show ¬P.res ≤ p.q by linarith [p.qh]]

lemma when_empty (h : Inv τ s) (hn : ¬waitY p s) :
    value p s ≤ (s.views.map (tokenV p)).sum := by
  unfold State.views value
  rw [sum_bins_views]
  apply list_sum_le
  intro B hB
  cases he : B.partner with
  | none =>
    simp only [score,Bin.views,he,Option.toList_none,List.map_cons,List.map_nil,List.sum_cons,
       List.sum_nil,add_zero,tokenV,token]
    split_ifs with hm hx hy
    · exact p.dn
    · exact (hn ⟨B,hB,he,hm,not_le.mp hx,hy⟩).elim
    · exact le_rfl
    · exact le_rfl
  | some c =>
    have hi := ((h.ok B hB).2.2 c he).2.2.1
    simp only [score,Bin.views,he,Option.toList_some,Option.isNone_some,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    split_ifs with hp
    · rw [tokenPos p B.main hp,zero_add]; exact side_le p _ _
    · have hp' : 1/2 < c.res := by by_contra hc; exact hp (hi.mpr hc)
      rw [tokenPos p c hp',add_zero]; exact side_le p _ _

lemma weighted (S : Finset ℕ) (a n v : ℕ → ℝ)
    (ha : ∑ i ∈ S, a i = 1) (hn : ∀ i ∈ S, 0 ≤ n i)
    (he : ∀ i ∈ S, n i - a i * (∑ k ∈ S, n k) ≤ 1)
    (havg : ∑ i ∈ S, a i * token p (v i) ≤ 0) :
    ∑ i ∈ S, n i * token p (v i) ≤ (S.card : ℝ) * (p.d + p.g) := by
  let N := ∑ i ∈ S, n i
  have hN : 0 ≤ N := sum_nonneg hn
  have haux : ∑ i ∈ S, ((n i - a i * N) * (token p (v i) + p.g)) ≤
      ∑ _i ∈ S, (p.d + p.g) := by
    apply Finset.sum_le_sum
    intro i hi
    have h0 : 0 ≤ token p (v i)+p.g := by unfold token;split_ifs <;> linarith [p.dn,p.gn]
    have h1 : token p (v i) ≤ p.d := by unfold token;split_ifs <;> linarith [p.dn,p.gn]
    exact (mul_le_mul_of_nonneg_right (he i hi) h0).trans (by rw [one_mul];linarith)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,nsmul_eq_mul] at haux
  have hz : ∑ i ∈ S, (n i - a i * N) = 0 := sum_dev_eq_zero S a n ha
  rw [hz,zero_mul,add_zero] at haux
  have hs : (∑ i ∈ S, (n i - a i * N) * token p (v i)) =
      (∑ i ∈ S, n i * token p (v i)) - (∑ i ∈ S, a i * token p (v i)) * N := by
    rw [Finset.sum_mul,← Finset.sum_sub_distrib];apply Finset.sum_congr rfl
    intro i _;ring
  linarith only [haux,hs,mul_nonpos_of_nonpos_of_nonneg havg hN]

theorem run_bound (τ : Table) (hτ : τ.WF) (m : ℝ) (hm : 1 ≤ m) (hs : 2*p.d+p.g ≤ 1)
    (init : ∀ s, Reach τ s → (s.views.map (tokenV p)).sum ≤ m * (p.d+p.g))
    (I : List Item) : value p ((v4 τ hτ).run I) ≤ m := by
  induction I using List.reverseRecOn with
  | nil =>
    change (0 : ℝ) ≤ m
    linarith
  | append_singleton I x ih =>
    by_cases hw : waitY p ((v4 τ hτ).run I)
    · exact (waiting p τ hτ I x hw).trans ih
    have hh := (v4 τ hτ).inv_run I
    have h := singleStep p hτ hh (v4_sep τ hτ I) x
    unfold Advance at h
    rw [show cap p ((v4 τ hτ).run I) = p.d from ite_eq_right hw] at h
    rw [OnlineAlg.run_append_single]
    refine h.trans ?_
    have p0 := (when_empty p hh hw).trans (init _ (v4_reach τ hτ I))
    nlinarith only [p0,mul_le_mul_of_nonneg_left hs (show 0 ≤ m by linarith),
      mul_le_mul_of_nonneg_right hm p.dn]
-- Instantiations for the concrete small and tiny pools.

theorem small_bound (τ : Table) (hτ : τ.WF) (j : ℕ) (hjL : τ.L < j) (hjM : j ≤ τ.M)
    (hsel : ∀ a, p.sel a = a.isSmJ j) (hs : 2*p.d+p.g ≤ 1)
    (havg : ∑ i ∈ τ.stypes j, τ.salpha j i * token p ((i : ℝ)*τ.ub j) ≤ 0)
    (I : List Item) : value p ((v4 τ hτ).run I) ≤ (τ.stypes j).card := by
  apply run_bound p τ hτ _ _ hs _ I
  · exact_mod_cast Finset.card_pos.mpr (hτ.stypes_ne j hjL hjM)
  intro s h
  set S := τ.stypes j
  set n : ℕ → ℝ := fun i => (cenN (cSm j i) s : ℝ)
  set r : ℕ → ℝ := fun i => token p ((i : ℝ)*τ.ub j)
  have hfact : ∀ v ∈ s.views, v.1.kind.isSmJ j = true → ∃ i ∈ S, v.1.kind = Kind.small j i ∧
      v.1.res = i * τ.ub j ∧ 1 ≤ v.1.items.length ∧ v.1.items.length ≤ i ∧
      (∀ y ∈ v.1.items, τ.b j < y.size ∧ y.size ≤ τ.ub j) ∧ 2 ≤ j := by
    intro v hv hj
    have hok := views_contOK h.inv hv
    have hX := (h.acc.vok v hv).1
    unfold ContOK at hok; unfold ContX at hX
    cases hk : v.1.kind <;> rw [hk] at hj hok hX <;> simp at hj
    rename_i j' i; subst hj
    obtain ⟨-, -, hi, hres, hlen, hy⟩ := hok
    obtain ⟨hj2, hy', hne⟩ := hX
    refine ⟨i, hi, rfl, hres, ?_, hlen, fun y hy0 => ⟨hy' y hy0, hy y hy0⟩, hj2⟩
    cases hl : v.1.items with
    | nil => exact absurd hl hne
    | cons a l => simp
  have hnone : ∀ v ∈ s.views, v.1.kind.isSmJ j = false → ∀ i, cSm j i v = 0 := by
    intro v hv hj i
    rcases v with ⟨c, b⟩
    cases hk : c.kind <;> simp_all
  -- charge
  have hch : (s.views.map (fun v => if v.1.kind.isSmJ j then token p v.1.res else 0)).sum =
      ∑ i ∈ S, n i * r i := by
    apply type_sum S (cSm j) _ r
    intro v hv
    by_cases hj : v.1.kind.isSmJ j = true
    · obtain ⟨i₀, hi₀, hk, hres, -⟩ := hfact v hv hj
      rw [ite_eq_left hj, hres]
      rcases v with ⟨c, b⟩
      simp only at hk ⊢
      simp only [cSm_mk, hk, Kind.isSm_small, beq_self_eq_true, Bool.true_and]
      rw [Finset.sum_eq_single i₀]
      · simp [r]
      · intro i _ hne; simp [Ne.symm hne]
      · intro hn; exact absurd hi₀ hn
    · rw [ite_eq_right hj]
      simp [hnone v hv (by simpa using hj)]

  unfold tokenV
  simp only [hsel]
  rw [hch]
  apply weighted p S (τ.salpha j) n (fun i => (i : ℝ)*τ.ub j) (hτ.salpha_sum j hjL hjM) (fun i _ => Nat.cast_nonneg _) _ havg
  intro i hi
  have := h.quota.qs j hjL hjM i hi
  simp only [n, ← h.acc.ctr.nS]; linarith

theorem tiny_bound (τ : Table) (hτ : τ.WF) (k : ℕ)
    (hsel : ∀ a, p.sel a = a.isTiK k) (hs : 2*p.d+p.g ≤ 1)
    (havg : ∑ i ∈ τ.ttypes, τ.talpha i * token p (τ.T i) ≤ 0)
    (I : List Item) : value p ((v4 τ hτ).run I) ≤ τ.ttypes.card := by
  apply run_bound p τ hτ _ _ hs _ I
  · exact_mod_cast Finset.card_pos.mpr hτ.ttypes_ne
  intro s h
  set S := τ.ttypes
  set n : ℕ → ℝ := fun i => (cenN (cTi k i) s : ℝ)
  set r : ℕ → ℝ := fun i => token p (τ.T i)
  have hfact : ∀ v ∈ s.views, v.1.kind.isTiK k = true → ∃ i ∈ S, v.1.kind = Kind.tiny k i ∧
      v.1.res = τ.T i ∧ (∀ y ∈ v.1.items, y.size ≤ τ.bandHi k) := by
    intro v hv hj
    have hok := views_contOK h.inv hv
    unfold ContOK at hok
    cases hkd : v.1.kind <;> rw [hkd] at hj hok <;> simp at hj
    rename_i k' i; subst hj
    obtain ⟨-, -, hi, hres, hy, -⟩ := hok
    exact ⟨i, hi, rfl, hres, fun y hy0 => (hy y hy0).2⟩
  have hnone : ∀ v ∈ s.views, v.1.kind.isTiK k = false → ∀ i, cTi k i v = 0 := by
    intro v hv hj i
    rcases v with ⟨c, b⟩
    cases hkd : c.kind <;> simp_all
  -- charge
  have hch : (s.views.map (fun v => if v.1.kind.isTiK k then token p v.1.res else 0)).sum =
      ∑ i ∈ S, n i * r i := by
    apply type_sum S (cTi k) _ r
    intro v hv
    by_cases hj : v.1.kind.isTiK k = true
    · obtain ⟨i₀, hi₀, hk, hres, -⟩ := hfact v hv hj
      rw [ite_eq_left hj, hres]
      rcases v with ⟨c, b⟩
      simp only at hk ⊢
      simp only [cTi_mk, hk, Kind.isTi_tiny, beq_self_eq_true, Bool.true_and]
      rw [Finset.sum_eq_single i₀]
      · simp [r]
      · intro i _ hne; simp [Ne.symm hne]
      · intro hn; exact absurd hi₀ hn
    · rw [ite_eq_right hj]
      simp [hnone v hv (by simpa using hj)]

  unfold tokenV
  simp only [hsel]
  rw [hch]
  apply weighted p S τ.talpha n τ.T hτ.talpha_sum (fun i _ => Nat.cast_nonneg _) _ havg
  intro i hi
  have := h.quota.qt k i hi
  simp only [n, ← h.acc.ctr.nT]; linarith
end
end C94.Barrier
