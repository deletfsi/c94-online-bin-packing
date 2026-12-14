module
-- Reduction from arbitrary real items to the two finite proxy menus.
public import C94.Grid

@[expose] public section


namespace C94.Temporal
open Classical Finset C94.Cert
noncomputable section

abbrev Proxy := ℝ × ℝ

def Knap (S : Finset Proxy) (cap density offset R : ℝ) : Prop :=
  ∀ m : Proxy → ℕ, (∑ z ∈ S, (m z : ℝ)*z.1) < cap →
    offset + cap*density + ∑ z ∈ S, (m z : ℝ)*(z.2-density*z.1) ≤ R

def Covered (S : Finset Proxy) (D : ℝ) (W : Item → ℝ) (x : Item) : Prop :=
  W x ≤ D*x.size ∨ ∃ z ∈ S, z.1 < x.size ∧ W x ≤ z.2

lemma cover_proxies (S : Finset Proxy) (D : ℝ) (W : Item → ℝ) (P : Item → Prop)
    (h : ∀ x, P x → Covered S D W x) :
    ∃ f : Item → Option Proxy, (∀ x, P x → f x = none → W x ≤ D*x.size) ∧
      ∀ x z, P x → f x = some z → z ∈ S ∧ z.1 < x.size ∧ W x ≤ z.2 := by
  have he : ∀ x, ∃ y : Option Proxy, P x →
      (y = none → W x ≤ D*x.size) ∧ ∀ z, y = some z → z ∈ S ∧ z.1 < x.size ∧ W x ≤ z.2 := by
    intro x
    by_cases hx : P x
    · rcases h x hx with ht | ⟨z,hz,hs,hw⟩
      · exact ⟨none,fun _ => ⟨fun _ => ht,fun _ h' => by cases h'⟩⟩
      · exact ⟨some z,fun _ => ⟨(fun h' => by cases h'),fun _ h' => by cases h'; exact ⟨hz,hs,hw⟩⟩⟩
    · exact ⟨none,fun hp => False.elim (hx hp)⟩
  choose f hf using he
  exact ⟨f,fun x hx => (hf x hx).1,fun x z hx => (hf x hx).2 z⟩

lemma knap_aux {S : Finset Proxy} {c ρ e R : ℝ} (hc : 0 < c) (h : Knap S c ρ e R)
    (m : Proxy → ℕ) (hm : (∀ z ∈ S, m z = 0) ∨ (∑ z ∈ S, (m z : ℝ)*z.1) < c) :
    ∑ z ∈ S, (m z : ℝ)*(z.2-ρ*z.1) ≤ R-e-c*ρ := by
  have hlt : (∑ z ∈ S, (m z : ℝ)*z.1) < c := by
    rcases hm with hm|hm
    · rw [Finset.sum_eq_zero (fun z hz => by simp [hm z hz])]; exact hc
    · exact hm
  linarith only [h m hlt]

lemma both {S T : Finset Proxy} {t y D R : ℝ} {W : Item → ℝ}
    (ht : 0 < t) (hy : t < y) (hd : 0 ≤ D)
    (hs : ∀ x : Item, x.size < 1-t → Covered S D W x)
    (hg : ∀ x : Item, x.size ≤ t → Covered T D W x)
    (hh : ∀ x : Item, 1-t ≤ x.size → W x ≤ 1)
    (hu : Knap S 1 D 0 R) (hr : Knap T y D 1 R) :
    ∀ B : List Item, load B ≤ 1 → weightOf W B ≤ R := by
  obtain ⟨a,ha,hpa⟩ := cover_proxies S D W (fun x => x.size < 1-t) hs
  obtain ⟨b,hb,hpb⟩ := cover_proxies T D W (fun x => x.size ≤ t) hg
  exact bin_weight_le_of_pricing W t y D R hy hd S Prod.fst Prod.snd a
    (R-0-1*D) ha hpa (knap_aux (by norm_num) hu) (by linarith) hh T Prod.fst Prod.snd b
    (R-1-y*D) hb hpb (knap_aux (by linarith) hr) (by linarith)

namespace Menu
variable {t : ℝ} {r : RowParams}
abbrev Choice (t : ℝ) (r : RowParams) := Option (Grid t r)
def W (a : Choice t r) : Item → ℝ :=
  match a with
  | none => C94.wt tbl t r
  | some G => wt tbl (G.plan tbl tbl_WF)
def density (a : Choice t r) : ℝ :=
  match a with
  | none => r.f * tbl.tinyD t r.w
  | some G => r.f * tinyD tbl (G.plan tbl tbl_WF)
def low (a : Choice t r) (j : ℕ) : ℝ :=
  if j ≤ tbl.L then
    if tbl.IsThr t j then r.u else if r.anc = some j then tbl.zA r.y r.w j else
      match a with
      | none => tbl.zL t r.w j
      | some G => zL tbl (G.plan tbl tbl_WF) j
  else
    match a with
    | none => tbl.zS t r.w j
    | some G => zS tbl (G.plan tbl tbl_WF) j

def lowMenu (a : Choice t r) := (Icc 2 tbl.M).image (fun j => (tbl.b j,low a j))
def gap (a : Choice t r) :=
  ((Icc 2 tbl.M).filter (fun j => tbl.b j < t)).image (fun j => (tbl.b j,low a j))
def highs (t : ℝ) (r : RowParams) : Finset Proxy :=
  (if ∃ j, tbl.IsThr t j then {(r.x,r.v)} else ∅) ∪
    ((Icc 2 tbl.L).filter (fun j => r.anc = some j)).image
      (fun j => (tbl.ancG r.y j,tbl.zA r.y r.w j + tbl.ancB r.y r.w j))
def huge (a : Choice t r) : Finset Proxy :=
  insert ((1:ℝ)/2,r.w) (match a with
    | none => ∅
    | some G => G.Q.image (fun b => (1-b.1,r.w+b.2)))
def whole (a : Choice t r) := lowMenu a ∪ highs t r ∪ huge a

lemma admissible (a : Choice t r) (hv : RowValid tbl t r) : Admissible t (W a) := by
  refine ⟨r,hv,?_⟩
  cases a with
  | none => exact Or.inl rfl
  | some G => exact Or.inr ⟨_,G.balanced tbl tbl_WF,rfl⟩

lemma density_nn (a : Choice t r) (hv : RowValid tbl t r) : 0 ≤ density a := by
  have hf : 0 ≤ r.f := by linarith [hv.f1]
  cases a with
  | none => exact mul_nonneg hf (Table.tinyD_nonneg tbl_WF tinyB_ge hv.w0 hv.w1)
  | some G =>
    unfold density
    apply mul_nonneg hf
    unfold tinyD
    apply div_nonneg _ (by linarith [tinyB_ge])
    exact sum_nonneg (fun i _ => mul_nonneg (tbl_WF.talpha_nonneg i) (bill_nn _))

lemma tiny (a : Choice t r) {x : Item} (hx : x.size ≤ tbl.b tbl.M) :
    W a x = density a*x.size := by
  have h : ¬ 1/2 < x.size := by linarith [tbl_WF.b_le_half (j := tbl.M) tbl_WF.M_ge le_rfl]
  cases a <;> simp only [W,density,C94.wt,wt,ite_eq_right h,ite_eq_right (not_lt.mpr hx)]

lemma big (a : Choice t r) (hv : RowValid tbl t r) (ht : t < 1/2)
    (x : Item) (hx : 1-t ≤ x.size) : W a x ≤ 1 := by
  have h : 1/2 < x.size := by linarith
  cases a with
  | none => simp only [W,C94.wt,ite_eq_left h]; exact chargeOf_le_one hv.w0 hv.w1
  | some G => simp only [W,wt,ite_eq_left h]; exact bill_le _

lemma huge_cover (a : Choice t r) (x : Item) (hx : 1/2 < x.size) (hx' : x.size < 1-t) :
    Covered (whole a) (density a) (W a) x := by
  right
  have hbase : ((1:ℝ)/2,r.w) ∈ whole a := mem_union.mpr (Or.inr (mem_insert_self _ _))
  cases a with
  | none =>
    refine ⟨_,hbase,hx,?_⟩
    simp only [W,C94.wt,ite_eq_left hx,chargeOf,ite_eq_right (not_le.mpr hx')]
    exact le_rfl
  | some G =>
    have he : W (some G) x = r.w + G.bonus x.size := by
      simp only [W,wt,ite_eq_left hx,bill,Grid.plan,Grid.positive,ite_eq_right (not_le.mpr hx')]
    obtain ⟨b,hb,hmax⟩ := Finset.exists_mem_eq_sup' G.ne (Grid.bump x.size)
    rw [he,Grid.bonus,hmax]
    unfold Grid.bump
    split
    · rename_i hb'
      refine ⟨(1-b.1,r.w+b.2),mem_union.mpr (Or.inr ?_),hb',le_rfl⟩
      exact mem_insert_of_mem (mem_image.mpr ⟨b,hb,rfl⟩)
    · exact ⟨_,hbase,hx,by simp⟩

lemma low_cost (a : Choice t r) (x : Item) {j : ℕ}
    (h₂ : 2 ≤ j) (hm : j ≤ tbl.M) (hl : tbl.b j < x.size) (hh : x.size ≤ tbl.ub j)
    (hs : tbl.IsThr t j → x.size ≤ t) (ha : r.anc = some j → ¬ tbl.ancG r.y j < x.size) :
    W a x = low a j := by
  by_cases hj : j ≤ tbl.L
  · cases a <;> simp only [W, low,ite_eq_left hj,tbl_WF.wt_large t r h₂ hj hl hh,
      wt_large tbl_WF _ h₂ hj hl hh] <;> split_ifs with ht hx hg he <;>
          first | rfl | simp_all
  · have hj' := lt_of_not_ge hj
    cases a <;> simp only [W,low,ite_eq_right hj,tbl_WF.wt_small t r h₂ hj' hm hl hh,
      wt_small tbl_WF _ h₂ hj' hm hl hh]


lemma gap_cover (a : Choice t r) (hv : RowValid tbl t r) (ht : t < 1/2)
    (x : Item) (hx : x.size ≤ t) : Covered (gap a) (density a) (W a) x := by
  by_cases h : x.size ≤ tbl.b tbl.M
  · exact Or.inl (tiny a h).le
  have hh : x.size ≤ 1/2 := by linarith
  obtain ⟨h₂,hm,hl,hu⟩ := tbl_WF.cls_spec (lt_of_not_ge h) hh
  have ha : r.anc = some (tbl.cls x.size) → ¬tbl.ancG r.y (tbl.cls x.size) < x.size := by
    intro he
    obtain ⟨-,hj,hy,-⟩ := hv.anc _ he
    have h3 := tbl_WF.large_lo _ h₂ hj
    linarith [hv.ty]
  right
  refine ⟨(tbl.b (tbl.cls x.size),low a (tbl.cls x.size)),?_,hl,
    (low_cost a x h₂ hm hl hu (fun _ => hx) ha).le⟩
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_Icc.mpr ⟨h₂,hm⟩,lt_of_lt_of_le hl hx⟩,rfl⟩

lemma full_cover (a : Choice t r) (hv : RowValid tbl t r)
    (x : Item) (hx : x.size < 1-t) : Covered (whole a) (density a) (W a) x := by
  by_cases h : x.size ≤ tbl.b tbl.M
  · exact Or.inl (tiny a h).le
  by_cases hh : 1/2 < x.size
  · exact huge_cover a x hh hx
  obtain ⟨h₂,hm,hl,hu⟩ := tbl_WF.cls_spec (lt_of_not_ge h) (not_lt.mp hh)
  right
  let j := tbl.cls x.size
  have hlw : (tbl.b j,low a j) ∈ whole a :=
    mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_image.mpr ⟨j,mem_Icc.mpr ⟨h₂,hm⟩,rfl⟩))))
  by_cases hit : tbl.IsThr t j ∧ t < x.size
  · refine ⟨(r.x,r.v),?_,lt_trans hv.xt hit.2,?_⟩
    · apply mem_union.mpr; left; apply mem_union.mpr; right
      apply mem_union.mpr; left
      rw [ite_eq_left (show ∃ k, tbl.IsThr t k from ⟨_,hit.1⟩)]
      exact mem_singleton.mpr rfl
    · have hh' := hit.1
      have hn := not_le.mpr hit.2
      have hj := hh'.2.1
      unfold j at hh'
      cases a <;> simp only [W,tbl_WF.wt_large t r h₂ hj hl hu,wt_large tbl_WF _ h₂ hj hl hu,
        ite_eq_left hh',ite_eq_right hn,le_refl]
  by_cases anc : r.anc = some j ∧ tbl.ancG r.y j < x.size
  · obtain ⟨-,hj,hy,-⟩ := hv.anc _ anc.1
    have hnt : ¬tbl.IsThr t j := fun he => by linarith [hv.ty,he.2.2.1,tbl_WF.large_lo j h₂ hj]
    refine ⟨(tbl.ancG r.y j,tbl.zA r.y r.w j + tbl.ancB r.y r.w j),?_,anc.2,?_⟩
    · apply mem_union.mpr; left; apply mem_union.mpr; right
      apply mem_union.mpr; right
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨h₂,hj⟩,anc.1⟩,rfl⟩
    · unfold j at hnt anc ⊢
      cases a <;> simp only [W,tbl_WF.wt_large t r h₂ hj hl hu,wt_large tbl_WF _ h₂ hj hl hu,
        ite_eq_right hnt,ite_eq_left anc.1,ite_eq_left anc.2,le_refl]
  exact ⟨_,hlw,hl,(low_cost a x h₂ hm hl hu (fun ht => not_lt.mp (fun hp => hit ⟨ht,hp⟩))
    (fun he hp => anc ⟨he,hp⟩)).le⟩

/-- For one fixed row only two finite unbounded-knapsack inequalities remain. -/
theorem sound (a : Choice t r) (hv : RowValid tbl t r)
    (ht0 : 0 < t) (ht : t < 1/2) {R : ℝ}
    (hs : Knap (whole a) 1 (density a) 0 R)
    (hg : Knap (gap a) r.y (density a) 1 R) :
    Admissible t (W a) ∧ ∀ B : List Item, load B ≤ 1 → weightOf (W a) B ≤ R :=
  ⟨admissible a hv,both ht0 hv.ty (density_nn a hv)
      (full_cover a hv) (gap_cover a hv ht) (big a hv ht) hs hg⟩

end Menu
def RowChecks (E : Finset ℝ) (R : ℝ) : Prop :=
  ∀ t, t ∉ E → 0 < t → t < 1/2 →
    ∃ r : RowParams, RowValid tbl t r ∧ ∃ a : Menu.Choice t r,
      Knap (Menu.whole a) 1 (Menu.density a) 0 R ∧
      Knap (Menu.gap a) r.y (Menu.density a) 1 R

theorem check_reduction (E : Finset ℝ) (R : ℝ) (h : RowChecks E R) :
    (∀ I, IsPacking I (c94.packing I)) ∧ c94.AdditiveBound R 12351 ∧
      c94.asymptoticRatio ≤ (R : EReal) := by
  apply reduce_to_pricing E
  intro t he ht0 ht1
  obtain ⟨r,hv,a,hs,hg⟩ := h t he ht0 ht1
  exact ⟨_,Menu.sound a hv ht0 ht1 hs hg⟩

end
end C94.Temporal
