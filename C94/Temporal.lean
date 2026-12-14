module
-- Temporal extension, 2026-12-13. Parts adapted from Will Kirschenman's
-- Weights.lean, Pools.lean and Accounting.lean (Apache-2.0).
public import C94.Barrier
public import C94.CertMaster

@[expose] public section


namespace C94.Temporal
open Classical Finset
noncomputable section

/-- A plan parametrizes the dynamic charges for one separating threshold.
The index 0 is reserved for nonordinary containers, 1 for all tiny pools,
and j+2 for small class j. -/
structure Plan (t : ℝ) (rp : RowParams) where
  price : ℝ → ℝ
  d : ℕ → ℝ
  g : ℕ → ℝ
  q : ℕ → ℝ
  d0 : d 0 = 0
  g0 : g 0 = 0
  qt : ∀ i, t < q i
  qh : ∀ i, q i ≤ 1/2
  q3 : ∀ i, 1/3 < q i
  dn : ∀ i, 0 ≤ d i
  gn : ∀ i, 0 ≤ g i
  gw : ∀ i, g i ≤ rp.w
  allowance : ∀ i, 2*d i + g i ≤ 1
  room : ∀ i, d i + rp.w + (rp.v-rp.u) ≤ 1
  pmin : ∀ V, 1/2 < V → rp.w ≤ price V
  pmax : ∀ V, 1/2 < V → price V ≤ 1
  lone : ∀ V, 1/2 < V → 1-V < t → price V = 1
  mono : ∀ V U, 1/2 < V → V ≤ U → price V ≤ price U
  toll : ∀ i V, 1/2 < V → 1-q i < V → rp.w + d i ≤ price V
  uv : rp.u ≤ rp.v
  w0 : 0 ≤ rp.w
  w1 : rp.w ≤ 1
  noAnc : rp.anc = none

def key : Kind → ℕ
  | .small j _ => j+2
  | .tiny _ _ => 1
  | _ => 0

variable {t : ℝ} {rp : RowParams}
def bill (D : Plan t rp) (i : ℕ) (V : ℝ) : ℝ :=
  if 1/2 < V then D.price V else if V ≤ t then 1 - rp.w - D.d i else 1

lemma bill_nn (D : Plan t rp) {i : ℕ} {V : ℝ} : 0 ≤ bill D i V := by
  unfold bill
  split_ifs with h
  · exact le_trans D.w0 (D.pmin V h)
  · linarith [D.room i,D.uv]
  · norm_num
lemma bill_le (D : Plan t rp) {i : ℕ} {V : ℝ} : bill D i V ≤ 1 := by
  unfold bill
  split_ifs with h
  · exact D.pmax V h
  · linarith [D.dn i,D.w0]
  · exact le_rfl
lemma plain_neg (D : Plan t rp) {V : ℝ} (h : ¬1/2 < V) :
    bill D 0 V = if V ≤ t then 1-rp.w else 1 := by unfold bill; rw [ite_eq_right h, D.d0,sub_zero]
lemma plain_mono (D : Plan t rp) {V U : ℝ} (h : 1/2 < V) (hu : V ≤ U) :
    bill D 0 V ≤ bill D 0 U := by
  simp only [bill,ite_eq_left h,ite_eq_left (lt_of_lt_of_le h hu)]
  exact D.mono V U h hu

def rS (τ : Table) (D : Plan t rp) (j i : ℕ) : ℝ := bill D (j+2) (i * τ.ub j)
def zS (τ : Table) (D : Plan t rp) (j : ℕ) : ℝ :=
  (∑ i ∈ τ.stypes j, τ.salpha j i * rS τ D j i) / ∑ i ∈ τ.stypes j, (i : ℝ) * τ.salpha j i
def rT (τ : Table) (D : Plan t rp) (i : ℕ) : ℝ := bill D 1 (τ.T i)
def tinyD (τ : Table) (D : Plan t rp) : ℝ := (∑ i ∈ τ.ttypes, τ.talpha i * rT τ D i) / τ.tinyB
def r1 (τ : Table) (D : Plan t rp) (j : ℕ) : ℝ := bill D 0 (τ.ub j)
def r2 (τ : Table) (D : Plan t rp) (j : ℕ) : ℝ := bill D 0 (2 * τ.ub j)
def zL (τ : Table) (D : Plan t rp) (j : ℕ) : ℝ :=
  ((1 - τ.d j) * r1 τ D j + τ.d j * r2 τ D j) / (1 + τ.d j)
lemma tinyD_le_two {τ : Table} (hτ : τ.WF) (hB : 1/2 ≤ τ.tinyB) (D : Plan t rp) :
    tinyD τ D ≤ 2 := by
  have hρ : ∑ i ∈ τ.ttypes, τ.talpha i * rT τ D i ≤ 1 := by
    rw [← hτ.talpha_sum]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (hτ.talpha_nonneg i) (bill_le D)
  unfold tinyD
  rw [div_le_iff₀ (by linarith)]; linarith

noncomputable def wt (τ : Table) (D : Plan t rp) (x : Item) : ℝ :=
  if 1 / 2 < x.size then bill D 0 x.size
  else if τ.b τ.M < x.size then
    if τ.cls x.size ≤ τ.L then
      (if τ.IsThr t (τ.cls x.size) then (if x.size ≤ t then rp.u else rp.v)
       else if rp.anc = some (τ.cls x.size) then
         τ.zA rp.y rp.w (τ.cls x.size) +
           (if τ.ancG rp.y (τ.cls x.size) < x.size then τ.ancB rp.y rp.w (τ.cls x.size) else 0)
       else zL τ D (τ.cls x.size))
    else zS τ D (τ.cls x.size)
  else rp.f * tinyD τ D * x.size

variable {τ : Table} (hτ : τ.WF)
include hτ
lemma wt_large (D : Plan t rp) {y : Item} {j : ℕ} (hj2 : 2 ≤ j) (hjL : j ≤ τ.L)
    (hb : τ.b j < y.size) (hu : y.size ≤ τ.ub j) :
    wt τ D y = (if τ.IsThr t j then (if y.size ≤ t then rp.u else rp.v)
       else if rp.anc = some j then
         τ.zA rp.y rp.w j + (if τ.ancG rp.y j < y.size then τ.ancB rp.y rp.w j else 0)
       else zL τ D j) := by
  have hjM : j ≤ τ.M := le_trans hjL hτ.L_le
  have h1 : ¬ 1 / 2 < y.size := by have := hτ.ub_le_half hj2 hjM; linarith
  have h2 : τ.b τ.M < y.size := lt_of_le_of_lt (hτ.bM_le_b hjM) hb
  have h3 := hτ.cls_eq (by omega) hjM hb hu
  unfold wt; rw [ite_eq_right h1, ite_eq_left h2, h3, ite_eq_left hjL]

/-- Weight of an item of small class `j`. -/
lemma wt_small (D : Plan t rp) {y : Item} {j : ℕ} (hj2 : 2 ≤ j) (hjL : τ.L < j)
    (hjM : j ≤ τ.M) (hb : τ.b j < y.size) (hu : y.size ≤ τ.ub j) :
    wt τ D y = zS τ D j := by
  have h1 : ¬ 1 / 2 < y.size := by have := hτ.ub_le_half hj2 hjM; linarith
  have h2 : τ.b τ.M < y.size := lt_of_le_of_lt (hτ.bM_le_b hjM) hb
  have h3 := hτ.cls_eq (by omega) hjM hb hu
  unfold wt; rw [ite_eq_right h1, ite_eq_left h2, h3, ite_eq_right (not_le.2 hjL)]

/-- Weight of a tiny item of band `k`. -/
lemma wt_tiny (D : Plan t rp) {y : Item} {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ τ.nb)
    (hu : y.size ≤ τ.bandHi k) : wt τ D y = rp.f * tinyD τ D * y.size := by
  have hH := hτ.bandHi_le_H hk1 hk
  have h1 : ¬ 1 / 2 < y.size := by
    have := hτ.b_le_half (j := τ.M) hτ.M_ge le_rfl; linarith
  have h2 : ¬ τ.b τ.M < y.size := by linarith
  unfold wt; rw [ite_eq_right h1, ite_eq_right h2]

omit hτ in
lemma wt_huge (D : Plan t rp) {y : Item} (h : 1 / 2 < y.size) :
    wt τ D y = bill D 0 y.size := by
  unfold wt; rw [ite_eq_left h]

omit hτ
noncomputable def contW (τ : Table) (D : Plan t rp) (c : Cont) : ℝ :=
  weightOf (wt τ D) c.items

/-- The total item weight of the input is the sum of the container weights of the final
state. -/
theorem weight_views (τ : Table) (hτ : τ.WF) (D : Plan t rp) (I : List Item) :
    weightOf (wt τ D) I =
      (((v4 τ hτ).run I).views.map (fun v => contW τ D v.1)).sum := by
  have hperm := (v4 τ hτ).pack_perm I
  rw [← weightOf_perm _ hperm, weightOf_flatten]
  change ((State.pack ((v4 τ hτ).run I)).map (weightOf (wt τ D))).sum = _
  unfold State.pack State.views
  generalize ((v4 τ hτ).run I).bins = bins
  induction bins with
  | nil => simp
  | cons B bins ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih]
    congr 1
    unfold Bin.items Bin.views contW
    cases B.partner <;> simp [weightOf]


theorem huge_pool {τ : Table} {s : State} (h : Reach τ s)  (D : Plan t rp) :
    (s.views.map (fun v => if v.1.kind.isH then bill D 0 v.1.res - contW τ D v.1
      else 0)).sum = 0 := by
  rw [list_sum_congr (g := fun _ => (0 : ℝ))]; · simp
  intro v hv
  split_ifs with hH
  · have hok := views_contOK h.inv hv
    unfold ContOK at hok
    cases hk : v.1.kind <;> rw [hk] at hH hok <;> simp at hH
    obtain ⟨x, hx, hr, hx2⟩ := hok
    unfold contW; rw [hx, hr]
    simp [weightOf, wt_huge D hx2]
  · rfl


theorem small_pool {τ : Table} (hτ : τ.WF) {s : State} (h : Reach τ s)
    (D : Plan t rp)  {j : ℕ} (hjL : τ.L < j)
    (hjM : j ≤ τ.M) :
    (s.views.map (fun v => if v.1.kind.isSmJ j then bill D (j+2) v.1.res - contW τ D v.1
      else 0)).sum ≤ τ.Lsmall j := by
  set S := τ.stypes j
  have hS : S.Nonempty := hτ.stypes_ne j hjL hjM
  set n : ℕ → ℝ := fun i => (cenN (cSm j i) s : ℝ) with hn
  set r : ℕ → ℝ := rS τ D j with hr
  set J : ℕ := S.max' hS
  -- container facts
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
  have hch : (s.views.map (fun v => if v.1.kind.isSmJ j then bill D (j+2) v.1.res else 0)).sum =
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
      · simp [r, rS]
      · intro i _ hne; simp [Ne.symm hne]
      · intro hn; exact absurd hi₀ hn
    · rw [ite_eq_right hj]
      simp [hnone v hv (by simpa using hj)]
  -- weight
  set N : ℝ := (s.views.map (fun v => if v.1.kind.isSmJ j then (v.1.items.length : ℝ) else 0)).sum
  have hW : (s.views.map (fun v => if v.1.kind.isSmJ j then contW τ D v.1 else 0)).sum =
      zS τ D j * N := by
    rw [← list_sum_mul]
    apply list_sum_congr
    intro v hv
    by_cases hj : v.1.kind.isSmJ j = true
    · obtain ⟨i₀, -, -, -, -, -, hy, hj2⟩ := hfact v hv hj
      rw [ite_eq_left hj, ite_eq_left hj]
      unfold contW
      rw [weightOf_const (c := zS τ D j) (fun y hy0 =>
        wt_small hτ D hj2 hjL hjM (hy y hy0).1 (hy y hy0).2)]
      ring
    · rw [ite_eq_right hj, ite_eq_right hj]; ring
  -- item count
  have hN : (∑ i ∈ S, (i : ℝ) * n i) - ((J : ℝ) - 1) ≤ N := by
    have htyp : (s.views.map (fun v => if v.1.kind.isSmJ j then (v.1.kind.typ : ℝ) else 0)).sum =
        ∑ i ∈ S, n i * i := by
      apply type_sum S (cSm j) _ (fun i => (i : ℝ))
      intro v hv
      by_cases hj : v.1.kind.isSmJ j = true
      · obtain ⟨i₀, hi₀, hk, -⟩ := hfact v hv hj
        rw [ite_eq_left hj]
        rcases v with ⟨c, b⟩
        simp only at hk ⊢
        simp only [cSm_mk, hk, Kind.isSm_small, beq_self_eq_true, Bool.true_and, Kind.typ_small]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hne; simp [Ne.symm hne]
        · intro hn; exact absurd hi₀ hn
      · rw [ite_eq_right hj]; simp [hnone v hv (by simpa using hj)]
    have hpt : ∀ v ∈ s.views, (if v.1.kind.isSmJ j then (v.1.kind.typ : ℝ) else 0) -
        ((J : ℝ) - 1) * (cOS j v : ℝ) ≤ (if v.1.kind.isSmJ j then (v.1.items.length : ℝ) else 0) := by
      intro v hv
      by_cases hj : v.1.kind.isSmJ j = true
      · obtain ⟨i₀, hi₀, hk, -, h1, h2, -, -⟩ := hfact v hv hj
        have hJ : i₀ ≤ J := S.le_max' i₀ hi₀
        rw [ite_eq_left hj, ite_eq_left hj]
        rcases v with ⟨c, b⟩
        simp only at hk h1 h2 ⊢
        simp only [cOS_mk, hk, Kind.isSmJ_small, beq_self_eq_true, Kind.typ_small, true_and]
        split_ifs with hlt
        · have : (i₀ : ℝ) ≤ J := by exact_mod_cast hJ
          have : (1 : ℝ) ≤ c.items.length := by exact_mod_cast h1
          push_cast; linarith
        · have : (i₀ : ℝ) ≤ c.items.length := by exact_mod_cast not_lt.1 hlt
          push_cast; linarith
      · rw [ite_eq_right hj, ite_eq_right hj]
        rcases v with ⟨c, b⟩
        simp only at hj ⊢
        simp [cOS_mk, hj]
    have hsum := list_sum_le hpt
    rw [list_sum_sub, htyp, list_sum_mul, ← cenN_real] at hsum
    have hO := h.acc.opn.oS j
    have hO' : (cenN (cOS j) s : ℝ) ≤ 1 := by exact_mod_cast hO
    have hJ1 : (1 : ℝ) ≤ J := by
      have := (hτ.stypes_ok j hjL hjM J (S.max'_mem hS)).1; exact_mod_cast this
    have : ∑ i ∈ S, (i : ℝ) * n i = ∑ i ∈ S, n i * i := Finset.sum_congr rfl (fun i _ => by ring)
    nlinarith
  -- quota deviations
  have he : ∀ i ∈ S, n i - τ.salpha j i * (∑ k ∈ S, n k) ≤ 1 := by
    intro i hi
    have := h.quota.qs j hjL hjM i hi
    simp only [n, ← h.acc.ctr.nS]; linarith
  have hdef := small_class_deficit S hS (τ.salpha j) r n N
    (fun i hi => (hτ.stypes_ok j hjL hjM i hi).1) (fun i _ => hτ.salpha_nonneg j i)
    (hτ.salpha_sum j hjL hjM) (fun i _ => bill_nn D)
    (fun i _ => bill_le D) he hN
  rw [list_sum_congr (fun v _ => ite_sub_ite _ _ _), list_sum_sub, hch, hW]
  unfold Table.Lsmall; rw [dite_eq_left hS]
  unfold zS
  exact hdef

/-! ## Tiny bands -/

theorem tiny_pool {τ : Table} (hτ : τ.WF) (hB : 1 / 2 ≤ τ.tinyB) {s : State} (h : Reach τ s)
     (D : Plan t rp)  (hf : 1 ≤ rp.f) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ τ.nb) :
    (s.views.map (fun v => if v.1.kind.isTiK k then bill D 1 v.1.res - contW τ D v.1
      else 0)).sum ≤ 3 * τ.ttypes.card := by
  set S := τ.ttypes
  have hS : S.Nonempty := hτ.ttypes_ne
  set n : ℕ → ℝ := fun i => (cenN (cTi k i) s : ℝ) with hn
  set r : ℕ → ℝ := rT τ D with hr
  set F : ℕ → ℝ := τ.Fband k with hF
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
  -- generic type sum over this band
  have htype : ∀ g : ℕ → ℝ, (s.views.map (fun v => if v.1.kind.isTiK k then g v.1.kind.typ
      else 0)).sum = ∑ i ∈ S, n i * g i := by
    intro g
    apply type_sum S (cTi k) _ g
    intro v hv
    by_cases hj : v.1.kind.isTiK k = true
    · obtain ⟨i₀, hi₀, hkd, -⟩ := hfact v hv hj
      rw [ite_eq_left hj]
      rcases v with ⟨c, b⟩
      simp only at hkd ⊢
      simp only [cTi_mk, hkd, Kind.isTi_tiny, beq_self_eq_true, Bool.true_and, Kind.typ_tiny]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne; simp [Ne.symm hne]
      · intro hn; exact absurd hi₀ hn
    · rw [ite_eq_right hj]; simp [hnone v hv (by simpa using hj)]
  -- charge
  have hch : (s.views.map (fun v => if v.1.kind.isTiK k then bill D 1 v.1.res else 0)).sum =
      ∑ i ∈ S, n i * r i := by
    rw [← htype r]
    apply list_sum_congr
    intro v hv
    by_cases hj : v.1.kind.isTiK k = true
    · obtain ⟨i₀, -, hkd, hres, -⟩ := hfact v hv hj
      rw [ite_eq_left hj, ite_eq_left hj, hres, hkd]; simp [r, rT]
    · rw [ite_eq_right hj, ite_eq_right hj]
  -- weight
  set Ld : ℝ := (s.views.map (fun v => if v.1.kind.isTiK k then load v.1.items else 0)).sum
  set dens := tinyD τ D
  have hW : (s.views.map (fun v => if v.1.kind.isTiK k then contW τ D v.1 else 0)).sum =
      rp.f * dens * Ld := by
    rw [← list_sum_mul]
    apply list_sum_congr
    intro v hv
    by_cases hj : v.1.kind.isTiK k = true
    · obtain ⟨-, -, -, -, hy⟩ := hfact v hv hj
      rw [ite_eq_left hj, ite_eq_left hj]
      unfold contW
      rw [weightOf_eq_sum (g := fun y => rp.f * dens * y.size)
        (fun y hy0 => wt_tiny hτ D hk1 hk (hy y hy0))]
      unfold weightOf load
      rw [list_sum_mul]
    · rw [ite_eq_right hj, ite_eq_right hj]; ring
  -- closed loads
  have hload : (∑ i ∈ S, n i * F i) - 1 ≤ Ld := by
    have hpt : ∀ v ∈ s.views, (if v.1.kind.isTiK k then F v.1.kind.typ else 0) -
        (cOT τ k v : ℝ) ≤ (if v.1.kind.isTiK k then load v.1.items else 0) := by
      intro v hv
      by_cases hj : v.1.kind.isTiK k = true
      · obtain ⟨i₀, hi₀, hkd, -⟩ := hfact v hv hj
        rw [ite_eq_left hj, ite_eq_left hj]
        rcases v with ⟨c, b⟩
        simp only at hkd ⊢
        simp only [cOT_mk, hkd, Kind.isTiK_tiny, beq_self_eq_true, Kind.typ_tiny, true_and]
        split_ifs with hop
        · have := hτ.Fband_le_T hk1 hk hi₀ (k := k)
          have := (hτ.T_ok i₀ hi₀).2
          have := load_nonneg c.items
          push_cast; simp only [F]; linarith
        · have := hτ.tiny_closed hkd (views_contOK h.inv hv) hop
          simp only [F]; push_cast; linarith
      · rw [ite_eq_right hj, ite_eq_right hj]
        rcases v with ⟨c, b⟩
        simp only at hj ⊢
        simp [cOT_mk, hj]
    have hsum := list_sum_le hpt
    rw [list_sum_sub, htype F, ← cenN_real] at hsum
    have hO : (cenN (cOT τ k) s : ℝ) ≤ 1 := by exact_mod_cast h.acc.opn.oT k
    linarith
  have he : ∀ i ∈ S, n i - τ.talpha i * (∑ l ∈ S, n l) ≤ 1 := by
    intro i hi
    have := h.quota.qt k i hi
    simp only [n, ← h.acc.ctr.nT]; linarith
  have hr0 : ∀ i ∈ S, 0 ≤ r i := fun i _ => bill_nn D
  have hr1 : ∀ i ∈ S, r i ≤ 1 := fun i _ => bill_le D
  have hpool := pool_charge_bound S τ.talpha r n hr0 hr1 he
  have hLd0 : 0 ≤ Ld := list_sum_nonneg (fun v _ => by split_ifs; exact load_nonneg _; rfl)
  have hdef := tiny_band_deficit S hS τ.talpha r F n Ld (∑ i ∈ S, n i * r i) τ.tinyB dens rp.f
    (fun i _ => hτ.talpha_nonneg i) hτ.talpha_sum hr0 (fun i _ => hτ.Fband_nonneg hk)
    (fun i hi => le_trans (hτ.Fband_le_T hk1 hk hi) (hτ.T_ok i hi).2)
    (Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)) he (Table.tinyB_le hk1 hk) (by linarith)
    rfl (tinyD_le_two hτ hB D) hload hLd0 hpool hf
  rw [list_sum_congr (fun v _ => ite_sub_ite _ _ _), list_sum_sub, hch, hW]
  exact hdef

theorem basic_pool {τ : Table} (hτ : τ.WF) {s : State} (h : Reach τ s)
    (D : Plan t rp)  {j : ℕ}
    (hnt : ¬ τ.IsThr t j) (hna : rp.anc ≠ some j) :
    (s.views.map (fun v => if v.1.kind.isL j then bill D 0 v.1.res - contW τ D v.1
      else 0)).sum ≤ 6 := by
  set r₁ := r1 τ D j
  set r₂ := r2 τ D j
  set S : ℝ := (cenN (cS j) s : ℝ)
  set P : ℝ := (cenN (cP j) s : ℝ)
  set N : ℝ := (cenN (cN j) s : ℝ)
  have hch : (s.views.map (fun v => if v.1.kind.isL j then bill D 0 v.1.res else 0)).sum ≤
      S * r₁ + P * r₂ := by
    have hpt : ∀ v ∈ s.views, (if v.1.kind.isL j then bill D 0 v.1.res else 0) ≤
        (cS j v : ℝ) * r₁ + (cP j v : ℝ) * r₂ := by
      intro v hv
      by_cases hj : v.1.kind.isL j = true
      · obtain ⟨hj2, hjL, hcls, hcase⟩ := large_fact h hv hj
        have hjM := le_trans hjL hτ.L_le
        have hub := hτ.ub_le_half hj2 hjM
        rw [ite_eq_left hj]
        rcases hcase with ⟨b, hk, x, hx, hr⟩ | ⟨b, hk, ⟨a, ha, hr⟩, h23⟩
        · rcases v with ⟨c, bb⟩
          simp only at hk hx hr ⊢
          simp only [cS_mk, cP_mk, hk, Kind.isS_single, Kind.isP_single, beq_self_eq_true]
          simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, one_mul,
            zero_mul, add_zero]
          obtain ⟨hxb, hxu⟩ := hcls x (by rw [hx]; simp)
          rw [hr]
          unfold Table.IsThr at hnt
          have hnt' : ¬ (τ.b j < t ∧ t ≤ τ.ub j) := fun h' => hnt ⟨hj2, hjL, h'⟩
          simp only [r₁, r1]
          rw [plain_neg D (show ¬ 1 / 2 < x.size by linarith),
            plain_neg D (show ¬ 1 / 2 < τ.ub j by linarith)]
          by_cases ht : t ≤ τ.b j
          · rw [ite_eq_right (show ¬ x.size ≤ t by linarith), ite_eq_right (show ¬ τ.ub j ≤ t by linarith)]
          · have : τ.ub j < t := by
              by_contra hc; exact hnt' ⟨not_le.1 ht, not_lt.1 hc⟩
            rw [ite_eq_left (show x.size ≤ t by linarith), ite_eq_left (show τ.ub j ≤ t by linarith)]
        · rcases v with ⟨c, bb⟩
          simp only at hk ha hr h23 ⊢
          simp only [cS_mk, cP_mk, hk, Kind.isS_pair, Kind.isP_pair, beq_self_eq_true]
          simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, one_mul,
            zero_mul, zero_add]
          have := (hcls a ha).2
          exact plain_mono D (by linarith) (by rw [hr]; linarith)
      · rw [ite_eq_right hj]
        rcases v with ⟨c, bb⟩
        simp only at hj
        have h1 : c.kind.isS j = false := by cases hk : c.kind <;> simp_all
        have h2 : c.kind.isP j = false := by cases hk : c.kind <;> simp_all
        simp [h1, h2]
    have := list_sum_le hpt
    rw [list_sum_add] at this
    simp only [S, P, cenN_real]
    have e1 : (s.views.map (fun v => (cS j v : ℝ) * r₁)).sum =
        (s.views.map (fun v => (cS j v : ℝ))).sum * r₁ := by
      rw [mul_comm, ← list_sum_mul]; exact list_sum_congr (fun _ _ => by ring)
    have e2 : (s.views.map (fun v => (cP j v : ℝ) * r₂)).sum =
        (s.views.map (fun v => (cP j v : ℝ))).sum * r₂ := by
      rw [mul_comm, ← list_sum_mul]; exact list_sum_congr (fun _ _ => by ring)
    linarith
  have hW : (s.views.map (fun v => if v.1.kind.isL j then contW τ D v.1 else 0)).sum =
      zL τ D j * N := by
    simp only [N, cenN_real]
    rw [← list_sum_mul]
    apply list_sum_congr
    intro v hv
    by_cases hj : v.1.kind.isL j = true
    · obtain ⟨hj2, hjL, hcls, -⟩ := large_fact h hv hj
      rw [ite_eq_left hj]
      rcases v with ⟨c, bb⟩
      simp only at hj hcls ⊢
      simp only [cN_mk, ite_eq_left hj]
      unfold contW
      rw [weightOf_const (c := zL τ D j) (fun y hy0 => by
        rw [wt_large hτ D hj2 hjL (hcls y hy0).1 (hcls y hy0).2, ite_eq_right hnt, ite_eq_right hna])]
      ring
    · rw [ite_eq_right hj]
      rcases v with ⟨c, bb⟩
      simp only at hj
      simp [cN_mk, hj]
  have hlc := h.acc.lc j
  have hdef := basic_large_deficit (hτ.d_pos j) (hτ.d_le j) (bill_nn D)
    (bill_le D) (bill_nn D) (bill_le D) hlc
    (r₁ := r₁) (r₂ := r₂)
  have hn : ((lcOf s j).n : ℝ) = S + P := nL_split h j
  have hP : ((lcOf s j).P : ℝ) = P := by
    simp only [lcOf, P]; exact_mod_cast h.acc.ctr.pL j
  have hN : ((lcOf s j).N : ℝ) = N := rfl
  rw [hn, hP, hN] at hdef
  rw [list_sum_congr (fun v _ => ite_sub_ite _ _ _), list_sum_sub, hW]
  unfold zL
  nlinarith


def ch (D : Plan t rp) (c : Cont) : ℝ := bill D (key c.kind) c.res
def side (D : Plan t rp) (n P : Cont) : ℝ :=
  if n.res ≤ t then (if P.res ≤ 1-D.q (key n.kind) then D.d (key n.kind) else 0)
  else if n.res ≤ D.q (key n.kind) then -D.g (key n.kind) else 0
def corr (D : Plan t rp) (a b : Cont) : ℝ :=
  if 1/2 < a.res then side D b a else side D a b
def penalty (D : Plan t rp) (B : Bin) : ℝ :=
  match B.partner with
  | none => 0
  | some c => corr D B.main c

lemma key_L {c : Cont} {k : ℕ} (hk : c.kind.isL k = true) : key c.kind = 0 := by
  cases h : c.kind <;> simp [h,key] at *
lemma side0 (D : Plan t rp) (a b : Cont) (ha : key a.kind = 0) : side D a b = 0 := by
  simp [side,ha,D.d0,D.g0]
lemma paid (D : Plan t rp) (a : Cont) (ha : 1/2 < a.res) : rp.w ≤ ch D a := by
  unfold ch bill; rw [ite_eq_left ha]; exact D.pmin a.res ha
lemma neg_floor (D : Plan t rp) (n P : Cont) (hn : ¬1/2 < n.res) :
    min (rp.v-rp.u) (1-rp.w) ≤ ch D n + side D n P := by
  unfold ch bill side
  rw [ite_eq_right hn]
  have h₁ : min (rp.v-rp.u) (1-rp.w) ≤ rp.v-rp.u := min_le_left _ _
  have h₂ : min (rp.v-rp.u) (1-rp.w) ≤ 1-rp.w := min_le_right _ _
  split_ifs <;> linarith [D.room (key n.kind),D.gw (key n.kind),D.w0]
lemma pay_pair (D : Plan t rp) (n P : Cont) (hn : ¬1/2 < n.res) (hp : 1/2 < P.res) :
    1 ≤ ch D n + ch D P + side D n P := by
  unfold ch bill side
  rw [ite_eq_right hn,ite_eq_left hp]
  by_cases h : n.res ≤ t
  · rw [ite_eq_left h,ite_eq_left h]
    split
    · linarith [D.pmin P.res hp]
    · rename_i he; linarith [D.toll (key n.kind) P.res hp (lt_of_not_ge he)]
  · rw [ite_eq_right h,ite_eq_right h]
    split <;> linarith [D.pmin P.res hp,D.gw (key n.kind),D.w0]
lemma flip (D : Plan t rp) {a b : Cont} (hs : 1/2 < a.res ↔ ¬1/2 < b.res) :
    corr D a b = corr D b a := by
  unfold corr; rw [if_congr hs rfl rfl]; split_ifs <;> simp_all

lemma companion (D : Plan t rp) {a b : Cont} (h : key a.kind = 0)
    (hs : 1/2 < a.res ↔ ¬1/2 < b.res) :
    (1/2 < a.res → min (rp.v-rp.u) (1-rp.w) ≤ ch D b + corr D a b) ∧
    (¬1/2 < a.res → rp.w ≤ ch D b + corr D a b) ∧ 0 ≤ ch D b + corr D a b := by
  by_cases ha : 1/2 < a.res
  · have hc : corr D a b = side D b a := ite_eq_left ha
    rw [hc]; have hn := neg_floor D b a (hs.mp ha)
    exact ⟨fun _ => hn,fun hh => False.elim (hh ha),
      le_trans (le_min (sub_nonneg.mpr D.uv) (sub_nonneg.mpr D.w1)) hn⟩
  · have hc : corr D a b = side D a b := ite_eq_right ha
    have hb : 1/2 < b.res := by by_contra hh; exact ha (hs.mpr hh)
    rw [hc,side0 D a b h,add_zero]
    exact ⟨fun hh => False.elim (ha hh),fun _ => paid D b hb, bill_nn D⟩

def rhs (τ : Table) (k : ℕ) (D : Plan t rp) (v : Cont × Bool) : ℝ :=
  if v.1.kind.isL k then contW τ D v.1 else ch D v.1
lemma thr_weight {τ : Table} (hτ : τ.WF) {t : ℝ} {rp : RowParams} (D : Plan t rp) (huv : rp.u ≤ rp.v) {k : ℕ}
    (hk : τ.IsThr t k) (l : List Item) (hcls : ∀ y ∈ l, τ.b k < y.size ∧ y.size ≤ τ.ub k) :
    rp.u * l.length + (if ∃ y ∈ l, t < y.size then rp.v - rp.u else 0) ≤
      weightOf (wt τ D) l := by
  induction l with
  | nil => simp [weightOf]
  | cons a l ih =>
    have ih' := ih (fun y hy => hcls y (by simp [hy]))
    have ha := hcls a (by simp)
    have hwa := wt_large hτ D hk.1 hk.2.1 ha.1 ha.2
    rw [ite_eq_left hk] at hwa
    unfold weightOf at ih' ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [hwa]
    by_cases hat : a.size ≤ t
    · rw [ite_eq_left hat]
      have : (∃ y ∈ a :: l, t < y.size) ↔ ∃ y ∈ l, t < y.size := by
        constructor
        · rintro ⟨y, hy, hty⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · exact absurd hty (not_lt.2 hat)
          · exact ⟨y, hy, hty⟩
        · rintro ⟨y, hy, hty⟩; exact ⟨y, by simp [hy], hty⟩
      rw [if_congr this rfl rfl]
      linarith
    · rw [ite_eq_right hat, ite_eq_left ⟨a, by simp, not_le.1 hat⟩]
      have : 0 ≤ (if ∃ y ∈ l, t < y.size then rp.v - rp.u else 0) := by
        split_ifs <;> linarith
      linarith

lemma earn_le {τ : Table} (hτ : τ.WF) {s : State} {t : ℝ} {rp : RowParams}
    (D : Plan t rp) (hF : FinalOK τ s t rp) {k : ℕ} (hk : τ.IsThr t k) {v : Cont × Bool} (hv : v ∈ s.views)
    (hj : v.1.kind.isL k = true) (other : ℝ)
    (hpos : 1 / 2 < v.1.res → v.2 = false → min (rp.v-rp.u) (1-rp.w) ≤ other)
    (hneg : ¬ 1 / 2 < v.1.res → v.2 = false → rp.w ≤ other) (h0 : 0 ≤ other)
    (hlone : v.2 = true → other = 0)
    (hbig : v.1.kind.isT k = true → t < v.1.res) :
    earn k t rp v ≤ contW τ D v.1 + other := by
  have hval := hF.valid
  obtain ⟨hj2, hjL, hcls, hcase⟩ := large_fact hF.reach hv hj
  have hvok := hF.reach.acc.vok v hv
  set pp := min (rp.v - rp.u) (1 - rp.w)
  have hpp1 : pp ≤ rp.v - rp.u := min_le_left _ _
  have hpp2 : pp ≤ 1 - rp.w := min_le_right _ _
  have hpp0 : 0 ≤ pp := le_min (by linarith [hval.uv]) (by linarith [hval.w1])
  have hW := thr_weight hτ D hval.uv hk v.1.items hcls
  rcases hcase with ⟨b, hk', x, hx, hr⟩ | ⟨b, hk', -, h23⟩
  · -- singleton
    obtain ⟨hxb, hxu⟩ := hcls x (by rw [hx]; simp)
    have hres : ¬ 1 / 2 < v.1.res := by
      have := hτ.ub_le_half hj2 (le_trans hjL hτ.L_le); rw [hr]; linarith
    rcases v with ⟨c, l⟩
    simp only at hk' hx hr hres hW hbig hpos hneg hlone ⊢
    unfold contW
    rw [hx] at hW ⊢
    cases b with
    | true =>
      have hbt := hbig (by simp [hk'])
      simp only [earn, cT_mk, cS_mk, cP_mk, cD_mk, cG_mk, hk', Kind.isT_single, Kind.isS_single,
        Kind.isP_single, Kind.isD_single, beq_self_eq_true, Bool.and_true]
      have hwx := wt_large hτ D hj2 hjL hxb hxu
      rw [ite_eq_left hk, ite_eq_right (by rw [← hr]; linarith)] at hwx
      simp [weightOf, hwx]; linarith
    | false =>
      have hl : l = false := by
        by_contra hc; simp at hc
        exact hvok.2 hc k hk' |>.elim
      simp only [earn, cT_mk, cS_mk, cP_mk, cD_mk, cG_mk, hk', Kind.isT_single, Kind.isS_single,
        Kind.isP_single, Kind.isD_single, beq_self_eq_true, Bool.and_false]
      have := hneg hres hl
      simp at hW ⊢
      split_ifs at hW <;> linarith [hval.uv]
  · -- pair
    have hX := hvok.1
    rcases v with ⟨c, l⟩
    simp only at hk' h23 hW hpos hneg hlone hX ⊢
    unfold ContX at hX; rw [hk'] at hX
    obtain ⟨-, -, hlen⟩ := hX
    simp only [earn, cT_mk, cS_mk, cP_mk, cD_mk, cG_mk, hk', Kind.isT_pair, Kind.isS_pair,
      Kind.isP_pair, Kind.isD_pair, beq_self_eq_true, Bool.true_and]
    unfold contW
    rw [hlen] at hW
    have hu0 := hval.u0
    cases l with
    | true =>
      have := hlone rfl
      cases b <;> simp at hW ⊢ <;> split_ifs at hW ⊢ <;> simp_all <;> nlinarith
    | false =>
      have := hpos (by linarith) rfl
      cases b <;> simp at hW ⊢ <;> split_ifs at hW <;> nlinarith
theorem bin_ineq {τ : Table} (hτ : τ.WF) {s : State} {t : ℝ} {rp : RowParams}
    (D : Plan t rp) (hF : FinalOK τ s t rp) {k : ℕ} (hk : τ.IsThr t k ∨ ∀ v ∈ s.views, v.1.kind.isL k = false)
    {B : Bin} (hB : B ∈ s.bins) :
    1 + (B.views.map (earn k t rp)).sum ≤
      (B.views.map (rhs τ k D)).sum + (B.views.map (fun v => (cL k v : ℝ))).sum + penalty D B := by
  have hval := hF.valid
  have hw0 := hval.w0; have hw1 := hval.w1
  obtain ⟨hmok, -, hpp⟩ := hF.reach.inv.ok B hB
  have hthr : ∀ v ∈ s.views, v.1.kind.isL k = true → τ.IsThr t k := by
    intro v hv hj
    rcases hk with hk | hk
    · exact hk
    · rw [hk v hv] at hj; exact absurd hj (by simp)
  cases hpB : B.partner with
  | none =>
    have hv : (B.main, true) ∈ s.views := by have := main_view_mem hB; simpa [hpB] using this
    obtain ⟨hsp, hsn⟩ := hF.sep B hB hpB
    simp only [penalty, Bin.views, hpB, Option.isNone_none, Option.toList_none, List.map_nil,
      List.map_cons, List.sum_cons, List.sum_nil, add_zero]
    by_cases hj : B.main.kind.isL k = true
    · have hk' := hthr _ hv hj
      have := earn_le hτ D hF hk' hv hj 0 (fun _ h => absurd h (by simp))
        (fun _ h => absurd h (by simp)) le_rfl (fun _ => rfl) (fun ht => by
          have hne : ¬ 1 / 2 < B.main.res := by
            have := large_res hτ hF.reach hv hj
            rcases this with ⟨-, -, h2⟩ | ⟨h1, -⟩
            · simp only at h2; linarith
            · rcases hk2 : B.main.kind <;> simp_all
          exact hsn hne)
      simp only [rhs, cL_mk, hj, ite_true, Bool.toNat_true, Nat.cast_one] at this ⊢
      linarith
    · have hj' : B.main.kind.isL k = false := by simpa using hj
      rw [earn_zero (v := (B.main, true)) hj']
      simp only [rhs, cL_mk, hj', Bool.toNat_false, Nat.cast_zero]
      simp only [Bool.false_eq_true, ite_false]
      by_cases hpos : 1 / 2 < B.main.res
      · unfold ch bill; rw [ite_eq_left hpos, D.lone _ hpos (hsp hpos)]
      · unfold ch bill; rw [ite_eq_right hpos,ite_eq_right (not_le.mpr (hsn hpos))]
  | some p =>
    obtain ⟨-, hfit, hsign, hpnt, hmnt⟩ := hpp p hpB
    have hvm : (B.main, false) ∈ s.views := by have := main_view_mem hB; simpa [hpB] using this
    have hvp : (p, false) ∈ s.views := mem_views.2 ⟨B, hB, by simp [Bin.views, hpB]⟩
    simp only [penalty, Bin.views, hpB, Option.isNone_some, Option.toList_some, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]

    by_cases hjm : B.main.kind.isL k = true
    · have hjp : p.kind.isL k = false := by
        by_contra hc; exact no_two_large hτ hF.reach hB hpB hjm (by simpa using hc)
      have hk' := hthr _ hvm hjm
      obtain ⟨ha,hb,hc⟩ := companion D (key_L hjm) hsign
      have := earn_le hτ D hF hk' hvm hjm (ch D p + corr D B.main p)
        (fun hpos _ => ha hpos) (fun hneg _ => hb hneg)
        hc (fun h => absurd h (by simp))
        (fun ht => absurd ((isTemp_iff _).2 ⟨k, ht⟩) hmnt)
      rw [earn_zero (v := (p, false)) hjp]
      simp only [rhs, cL_mk, hjm, hjp, ite_true, Bool.toNat_true, Bool.toNat_false, Nat.cast_one,
        Nat.cast_zero, Bool.false_eq_true, ite_false] at this ⊢
      linarith
    · have hjm' : B.main.kind.isL k = false := by simpa using hjm
      rw [earn_zero (v := (B.main, false)) hjm']
      by_cases hjp : p.kind.isL k = true
      · have hk' := hthr _ hvp hjp
        have hsign' : 1/2 < p.res ↔ ¬1/2 < B.main.res := by
          exact ⟨fun hp hm => (hsign.mp hm) hp,fun hm => by by_contra hp; exact hm (hsign.mpr hp)⟩
        obtain ⟨ha,hb,hc⟩ := companion D (key_L hjp) hsign'
        rw [← flip D hsign] at ha hb hc
        have := earn_le hτ D hF hk' hvp hjp (ch D B.main + corr D B.main p)
          (fun hpos _ => ha hpos) (fun hneg _ => hb hneg)
          hc (fun h => absurd h (by simp))
          (fun ht => absurd ((isTemp_iff _).2 ⟨k, ht⟩) hpnt)
        simp only [rhs, cL_mk, hjm', hjp, ite_true, Bool.toNat_true, Bool.toNat_false, Nat.cast_one,
          Nat.cast_zero, Bool.false_eq_true, ite_false] at this ⊢
        linarith
      · have hjp' : p.kind.isL k = false := by simpa using hjp
        rw [earn_zero (v := (p, false)) hjp']
        simp only [rhs, cL_mk, hjm', hjp', Bool.toNat_false, Nat.cast_zero, Bool.false_eq_true,
          ite_false]
        by_cases hpos : 1 / 2 < B.main.res
        · unfold corr; rw [ite_eq_left hpos]
          have := pay_pair D p B.main (hsign.mp hpos) hpos; linarith
        · have hpp' : 1/2 < p.res := by by_contra hc; exact hpos (hsign.2 hc)
          unfold corr; rw [ite_eq_right hpos]
          have := pay_pair D B.main p hpos hpp'; linarith

def smRule (D : Plan t rp) (j : ℕ) : Barrier.Rule where
  sel := fun a => a.isSmJ j
  single := fun _ _ => rfl
  pair := fun _ _ => rfl
  t := t
  q := D.q (j+2)
  d := D.d (j+2)
  g := D.g (j+2)
  tq := D.qt _
  qh := D.qh _
  q3 := D.q3 _
  dn := D.dn _
  gn := D.gn _

def tiRule (D : Plan t rp) (k : ℕ) : Barrier.Rule where
  sel := fun a => a.isTiK k
  single := fun _ _ => rfl
  pair := fun _ _ => rfl
  t := t
  q := D.q 1
  d := D.d 1
  g := D.g 1
  tq := D.qt _
  qh := D.qh _
  q3 := D.q3 _
  dn := D.dn _
  gn := D.gn _

def Balanced (τ : Table) (D : Plan t rp) : Prop :=
  (∀ j ∈ Ioc τ.L τ.M, ∑ i ∈ τ.stypes j, τ.salpha j i *
          Barrier.token (smRule D j) ((i : ℝ)*τ.ub j) ≤ 0) ∧
  (∀ k ∈ Icc 1 τ.nb, ∑ i ∈ τ.ttypes, τ.talpha i *
          Barrier.token (tiRule D k) (τ.T i) ≤ 0)

def extra (τ : Table) : ℝ :=
  (∑ j ∈ Ioc τ.L τ.M, ((τ.stypes j).card : ℝ)) + (τ.nb : ℝ)*τ.ttypes.card

lemma side_sum (D : Plan t rp) (n P : Cont) (hn : ContOK τ n) :
    side D n P = (∑ j ∈ Ioc τ.L τ.M, Barrier.side (smRule D j) n P) +
      ∑ k ∈ Icc 1 τ.nb, Barrier.side (tiRule D k) n P := by
  unfold ContOK at hn
  cases hk : n.kind with
  | small j i =>
    rw [hk] at hn
    obtain ⟨h1,h2,-⟩ := hn
    simp [Barrier.side,smRule,tiRule,side,hk,key,Finset.sum_ite_eq,h1,h2]
    rfl
  | tiny k i =>
    rw [hk] at hn
    obtain ⟨h1,h2,-⟩ := hn
    simp [Barrier.side,smRule,tiRule,side,hk,key,Finset.sum_ite_eq,h1,h2]
    rfl
  | _ => simp [Barrier.side,smRule,tiRule,side,hk,key,D.d0,D.g0]

lemma penalty_sum (D : Plan t rp) {s : State} (h : Inv τ s) {B : Bin} (hB : B ∈ s.bins) :
    penalty D B = (∑ j ∈ Ioc τ.L τ.M, Barrier.score (smRule D j) B) +
      ∑ k ∈ Icc 1 τ.nb, Barrier.score (tiRule D k) B := by
  obtain ⟨hm, -, hp⟩ := h.ok B hB
  cases he : B.partner with
  | none => simp [penalty,Barrier.score,he]
  | some c =>
    obtain ⟨hc,-⟩ := hp c he
    by_cases hpos : 1/2 < B.main.res
    · simp only [penalty,Barrier.score,corr,he,ite_eq_left hpos]
      exact side_sum D c B.main hc
    · simp only [penalty,Barrier.score,corr,he,ite_eq_right hpos]
      exact side_sum D B.main c hm

theorem aggregate (τ : Table) (hτ : τ.WF) (D : Plan t rp) (hd : Balanced τ D) (I : List Item) :
    (((v4 τ hτ).run I).bins.map (penalty D)).sum ≤ extra τ := by
  have h := v4_reach τ hτ I
  rw [list_sum_congr (fun _ hB => penalty_sum D h.inv hB), list_sum_add,
      list_sum_finset,list_sum_finset]
  unfold extra
  refine add_le_add (Finset.sum_le_sum ?_) ?_
  · intro j hj
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hj
    exact Barrier.small_bound (smRule D j) τ hτ j h1 h2 (fun _ => rfl)
      (D.allowance (j+2)) (hd.1 j hj) I
  · have hb := Finset.sum_le_sum (s := Icc 1 τ.nb) (fun k hk =>
        Barrier.tiny_bound (tiRule D k) τ hτ k (fun _ => rfl) (D.allowance 1) (hd.2 k hk) I)
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,show τ.nb + 1 - 1 = τ.nb by omega] at hb
    exact hb
theorem accounting (τ : Table) (hτ : τ.WF) (hB : 1 / 2 ≤ τ.tinyB) (I : List Item) (t : ℝ)

    (hsep : ∀ B ∈ ((v4 τ hτ).run I).bins, B.partner = none →
      (1 / 2 < B.main.res → 1 - B.main.res < t) ∧ (¬ 1 / 2 < B.main.res → t < B.main.res))
    (rp : RowParams) (hv : RowValid τ t rp) (D : Plan t rp) (hd : Balanced τ D) :
    ((v4 τ hτ).cost I : ℝ) ≤ weightOf (wt τ D) I + τ.Cconst + extra τ := by
  set s : State := (v4 τ hτ).run I with hs
  have hR : Reach τ s := v4_reach τ hτ I
  have hF : FinalOK τ s t rp := ⟨hR, hsep, hv⟩
  set k := thrK τ t
  have hk : τ.IsThr t k ∨ ∀ v ∈ s.views, v.1.kind.isL k = false := by
    by_cases hex : ∃ j, τ.IsThr t j
    · exact Or.inl (thrK_spec hex)
    · right
      intro v hv'
      have hk0 : k = 0 := thrK_none hex
      by_contra hc
      have := (large_fact hR hv' (by simpa using hc)).1
      omega
  -- sum of the per-bin inequalities
  have hbins := list_sum_le (l := s.bins) (fun B hB' => bin_ineq hτ D hF hk hB')
  rw [list_sum_add, list_sum_add, list_sum_add] at hbins
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] at hbins
  have e1 := sum_bins_views (earn k t rp) s.bins
  have e2 := sum_bins_views (rhs τ k D) s.bins
  have e3 := sum_bins_views (fun v => (cL k v : ℝ)) s.bins
  rw [← e1, ← e2, ← e3] at hbins
  change (s.bins.length : ℝ) + (s.views.map (earn k t rp)).sum ≤
    (s.views.map (rhs τ k D)).sum + (s.views.map (fun v => (cL k v : ℝ))).sum + (s.bins.map (penalty D)).sum at hbins
  -- the threshold class
  have hthr : (s.views.map (fun v => (cL k v : ℝ))).sum - 14 ≤ (s.views.map (earn k t rp)).sum := by
    rcases hk with hk | hk
    · have := thr_bound τ hτ I hF hk
      have e : (cenN (cL k) s : ℝ) = (s.views.map (fun v => (cL k v : ℝ))).sum := cenN_real _ _
      rw [← e]; exact this
    · have h1 : (s.views.map (fun v => (cL k v : ℝ))).sum = 0 := by
        rw [list_sum_congr (g := fun _ => (0 : ℝ))]; · simp
        rintro ⟨c, b⟩ hv'; simp [cL_mk, hk _ hv']
      have h2 : (s.views.map (earn k t rp)).sum = 0 := by
        rw [list_sum_congr (g := fun _ => (0 : ℝ))]; · simp
        intro v hv'; exact earn_zero (hk v hv')
      linarith
  -- regroup the right-hand side
  set g : Cont × Bool → ℝ := fun v =>
    if v.1.kind.isL k then 0 else ch D v.1 - contW τ D v.1
  have hrhs : (s.views.map (rhs τ k D)).sum =
      (s.views.map (fun v => contW τ D v.1)).sum + (s.views.map g).sum := by
    rw [← list_sum_add]
    apply list_sum_congr
    intro v _
    simp only [rhs, g]; split_ifs <;> ring
  have hW := weight_views τ hτ D I
  rw [← hs] at hW
  have hg : (s.views.map g).sum ≤ τ.Cconst - 14 := by
    rw [pool_decomp hR g]
    -- huge pool
    have hH : (s.views.map (fun v => if v.1.kind.isH then g v else 0)).sum = 0 := by
      refine Eq.trans ?_ (huge_pool hR D)
      apply list_sum_congr
      rintro ⟨c, b⟩ _
      by_cases h1 : c.kind.isH = true
      · have h2 : c.kind.isL k = false := by cases hkd : c.kind <;> simp_all
        have hk0 : key c.kind = 0 := by cases he : c.kind <;> simp [he,key] at h1 ⊢
        simp [g,h1,h2,ch,hk0]
      · simp [h1]
    -- large classes
    have hL : ∀ j ∈ Icc 2 τ.L,
        (s.views.map (fun v => if v.1.kind.isL j then g v else 0)).sum ≤ 6 := by
      intro j hj
      by_cases hjk : j = k
      · subst hjk
        rw [list_sum_congr (g := fun _ => (0 : ℝ))]; · simp
        intro v _; simp only [g]; split_ifs <;> rfl
      · have hnt : ¬ τ.IsThr t j := by
          intro hj'
          rcases hk with hk | -
          · exact hjk (isThr_unique hτ hj' hk)
          · exact hjk (by
              have hex : ∃ j, τ.IsThr t j := ⟨j, hj'⟩
              exact isThr_unique hτ hj' (thrK_spec hex))
        have hcongr : (s.views.map (fun v => if v.1.kind.isL j then g v else 0)).sum =
            (s.views.map (fun v => if v.1.kind.isL j then bill D 0 v.1.res -
              contW τ D v.1 else 0)).sum := by
          apply list_sum_congr
          intro v _
          simp only [g]
          by_cases h1 : v.1.kind.isL j = true
          · have h2 : v.1.kind.isL k = false := by
              by_contra hc; exact hjk (isL_unique h1 (by simpa using hc))
            simp [h1,h2,ch,key_L h1]
          · simp [h1]
        rw [hcongr]
        by_cases ha : rp.anc = some j
        · rw [D.noAnc] at ha; cases ha
        · exact basic_pool hτ hR D hnt ha
    -- small classes
    have hS : ∀ j ∈ Ioc τ.L τ.M,
        (s.views.map (fun v => if v.1.kind.isSmJ j then g v else 0)).sum ≤ τ.Lsmall j := by
      intro j hj
      obtain ⟨hjL, hjM⟩ := mem_Ioc.1 hj
      refine le_trans (le_of_eq ?_) (small_pool hτ hR D hjL hjM)
      apply list_sum_congr
      rintro ⟨c, b⟩ _
      by_cases h1 : c.kind.isSmJ j = true
      · have h2 : c.kind.isL k = false := by cases hkd : c.kind <;> simp_all
        have hk0 : key c.kind = j+2 := by cases he : c.kind <;> simp [he,key] at h1 ⊢; simp_all
        simp [g,h1,h2,ch,hk0]
      · simp [h1]
    -- tiny bands
    have hT : ∀ k' ∈ Icc 1 τ.nb,
        (s.views.map (fun v => if v.1.kind.isTiK k' then g v else 0)).sum ≤
          3 * τ.ttypes.card := by
      intro k' hk'
      obtain ⟨hk1, hkn⟩ := mem_Icc.1 hk'
      refine le_trans (le_of_eq ?_) (tiny_pool hτ hB hR D hv.f1 hk1 hkn)
      apply list_sum_congr
      rintro ⟨c, b⟩ _
      by_cases h1 : c.kind.isTiK k' = true
      · have h2 : c.kind.isL k = false := by cases hkd : c.kind <;> simp_all
        have hk0 : key c.kind = 1 := by cases he : c.kind <;> simp [he,key] at h1 ⊢
        simp [g,h1,h2,ch,hk0]
      · simp [h1]
    have hL' := Finset.sum_le_sum hL
    have hS' := Finset.sum_le_sum hS
    have hT' := Finset.sum_le_sum hT
    simp only [Finset.sum_const, nsmul_eq_mul] at hL' hT'
    rw [Nat.card_Icc, show τ.nb + 1 - 1 = τ.nb by omega] at hT'
    rw [hH]
    unfold Table.Cconst
    linarith
  have hpen := aggregate τ hτ D hd I
  rw [← hs] at hpen
  rw [cost_eq τ hτ I, ← hs, hW]
  linarith

end
end C94.Temporal
