module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open C94.Cert Num Reduced Eval
set_option autoImplicit false
set_option maxHeartbeats 2400000
attribute [local irreducible] propL bL resL records
lemma inject {x y : ℚ} (h : (x:ℝ) = (y:ℝ)) : x = y := by exact_mod_cast h
@[simp] lemma rplus (x y : F) : rat (plus x y) = rat x + rat y := by apply inject; simp
@[simp] lemma rtimes (x y : F) : rat (times x y) = rat x * rat y := by apply inject; simp
@[simp] lemma rle {x y : F} : le x y = true ↔ rat x ≤ rat y := by rw [← Rat.cast_le (K:=ℝ)];simp
@[simp] lemma rlt {x y : F} : lt x y = true ↔ rat x < rat y := by rw [← Rat.cast_lt (K:=ℝ)];simp
@[simp] lemma req {x y : F} : eq x y = true ↔ rat x = rat y := by rw [← Rat.cast_inj (α:=ℝ)];simp
@[simp] lemma rzero : rat (0,0) = 0 := by norm_num [rat]
@[simp] lemma rone : rat (1,0) = 1 := by norm_num [rat]
@[simp] lemma rhalf : rat (1,1) = 1/2 := by norm_num [rat]
@[simp] lemma rg : rat (11,19) = 11/20 := by norm_num [rat]
@[simp] lemma rraw (x : F) : rat (ofRaw x) = raw x := by apply inject; simp
@[simp] lemma rmid (p : Record) : rat (half p) = middle p := by simp [middle,half];ring
def fm (a : MarkF) : Mark := (rat a.1,rat a.2)
lemma tab_spec : tab.map fm = rates := by
  norm_num [tab,fm,rates,rat]
lemma top_spec (f : MarkF → F) (g : Mark → ℚ) (h : ∀ a, rat (f a) = g (fm a)) :
    rat (top f tab) = peak g rates := by
  rw [←tab_spec]
  generalize tab = l
  induction l with
  | nil => simp [top,peak]
  | cons a l ih =>
    rw [top,List.map_cons,peak]
    simp only [apply_ite rat,rle,h,ih]
    split
    · exact (max_eq_left (by assumption)).symm
    · exact (max_eq_right (le_of_not_ge (by assumption))).symm
lemma tip_spec (x : F) : rat (tip x) = peak (bump (rat x)) rates := by
  apply top_spec
  intro a
  simp only [apply_ite rat,rlt,rplus,rone,rzero,bump,fm]
  simp only [show 1 < rat x + rat a.1 ↔ 1 - rat a.1 < rat x by constructor <;> intro <;> linarith]
  rfl
def VR (v : ℕ → F) (i : ℕ) := rat (v i)
lemma sw_spec (v : ℕ → F) (f : F → F) (l : Shares) :
    rat (sw v f l) = weighted l (fun i => rat (f (v i))) := by
  induction l with
  | nil => simp [sw,weighted]
  | cons e l ih => rw [sw,rplus,rtimes,rraw,ih];simp [weighted]
lemma cut_spec (m : Model) (t : F) :
    rat (cutF m t) = peak (reward m.l (VR m.v) (rat t)) rates := by
  unfold cutF
  dsimp only
  apply top_spec
  intro a
  simp only [apply_ite rat,rle,rtimes,sw_spec,rlt,rone,rzero,Bool.and_eq_true,rg,fm,VR,reward,X,Y]
  split
  · exact (min_eq_left (by assumption)).symm
  · exact (min_eq_right (le_of_not_ge (by assumption))).symm
lemma stable_spec {p : Record} {t h x : F} (hst : stable t h x = true)
    (hl : rat t ≤ middle p) (hu : middle p < rat h) :
    (rat x ≤ rat t ↔ rat x ≤ middle p) ∧
    (1 ≤ rat t + rat x ↔ 1 - middle p ≤ rat x) := by
  simp only [stable,Bool.and_eq_true,Bool.or_eq_true,rle,rone,rplus] at hst
  rcases hst with ⟨ha|ha,hb|hb⟩ <;> constructor <;> constructor <;> intro <;> linarith
lemma charge_spec {p : Record} {t h x : F} (hst : stable t h x = true)
    (hl : rat t ≤ middle p) (hu : middle p < rat h) :
    fee p (rat x) =
      (1-rat p.w)*rat (charge t p.active false x) + rat p.w*rat (charge t p.active true x) := by
  obtain ⟨hx,hx'⟩ := stable_spec hst hl hu
  simp only [charge,fee,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,apply_ite rat,
    rplus,rone,rzero,rle,rlt,rhalf,tip_spec,hx,hx']
  split_ifs <;> ring
def stableL (t h : F) (v : ℕ → F) (l : Shares) : Bool :=
  l.all (fun e => Nat.beq e.2.1 0 || stable t h (v e.1))
lemma wcongr {t h : F} {v : ℕ → F} {l : Shares} (f g : ℕ → ℚ)
    (hs : stableL t h v l = true) (he : ∀ i, stable t h (v i) = true → f i = g i) :
    weighted l f = weighted l g := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [stableL,List.all_cons,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at hs
    have hh := ih hs.2
    simp only [weighted,List.map_cons,List.sum_cons] at hh ⊢
    rw [hh]
    rcases hs.1 with hz|hz
    · simp [raw,hz]
    · rw [he _ hz]
lemma discount_spec {p : Record} {t h : F} {m : Model} (hs : stableL t h m.v m.l = true)
    (hl : rat t ≤ middle p) (hu : middle p < rat h) :
    rat (cutF m t) = peak (reward m.l (VR m.v) (middle p)) rates := by
  rw [cut_spec]
  have H : reward m.l (VR m.v) (rat t) = reward m.l (VR m.v) (middle p) := by
    funext a
    unfold reward X Y
    congr 2
    · apply wcongr _ _ hs
      intro i hi
      simp only [VR,(stable_spec hi hl hu).1]
      rfl
    · apply wcongr _ _ hs
      intro i hi
      simp only [VR,← not_le,(stable_spec hi hl hu).1]
  rw [H]
lemma splitW (l : Shares) (a b : ℚ) (f g : ℕ → ℚ) :
    weighted l (fun i => a * f i + b * g i) = a * weighted l f + b * weighted l g := by
  induction l with
  | nil => simp [weighted]
  | cons e l ih =>
    simp only [weighted,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]; ring
def theoretical (m : Model) (p : Record) :=
  (weighted m.l (fun i => fee p (VR m.v i)) -
     if m.rebate && p.active then peak (reward m.l (VR m.v) (middle p)) rates else 0) / rat m.den
def mix (p : Record) (a : Piece) :=
  (1-rat p.w)*raw (ln p.active a,a.den) + rat p.w*raw (rn p.active a,a.den)
lemma pay_spec {p : Record} {t : F} {a : Piece} {m : Model}
    (hd : 0 < rat m.den) (hs : stableL t a.hi m.v m.l = true)
    (hl : rat t ≤ middle p) (hu : middle p < rat a.hi) (hp : payOK m t a p.active = true) :
    theoretical m p = mix p a := by
  have he : weighted m.l (fun i => fee p (VR m.v i)) =
    weighted m.l (fun i => (1-rat p.w)*rat (charge t p.active false (m.v i)) +
       rat p.w*rat (charge t p.active true (m.v i))) := by
    apply wcongr _ _ hs
    exact fun i hi => charge_spec hi hl hu
  simp only [payOK,Bool.and_eq_true,req,rplus,rtimes,rraw,apply_ite rat,rzero,
    discount_spec hs hl hu,sw_spec] at hp
  unfold theoretical mix
  rw [he,splitW,← hp.1,← hp.2,div_eq_iff (ne_of_gt hd)]
  simp only [Bool.and_eq_true]
  ring
lemma seg_spec {m : Model} {l : List Piece} {p : Record} {t : F}
    (hd : 0 < rat m.den) (ht : rat t ≤ middle p) (hh : middle p < 1/2)
    (hc : segOK m t l = true) :
    0 < (selectP (half p) l).den ∧ theoretical m p = mix p (selectP (half p) l) := by
  induction l generalizing t with
  | nil => simp only [segOK,req,rhalf] at hc;linarith
  | cons a l ih =>
    simp only [segOK,Bool.and_eq_true,Nat.blt_eq] at hc
    obtain ⟨⟨⟨⟨ha,hs⟩,hf⟩,hu⟩,hr⟩ := hc
    rw [selectP]
    split
    · rename_i hl
      rw [rlt,rmid] at hl
      refine ⟨ha,pay_spec hd hs ht hl ?_⟩
      cases p.active <;> assumption
    · rename_i hl
      rw [rlt,rmid] at hl
      exact ih (not_lt.mp hl) hr
lemma mid_lt (p : Record) (hv : Valid p) : middle p < 1/2 := by
  rw [← Rat.cast_lt (K:=ℝ),middle_eq]
  simpa using hv.valid.ty.trans_le hv.high
lemma col_spec {c : Column} (p : Record) (hv : Valid p) (hc : columnOK c = true) :
    0 < (selectP (half p) c.data).den ∧
    theoretical (model c.j) p = mix p (selectP (half p) c.data) := by
  simp only [columnOK,Bool.and_eq_true,rlt,rzero] at hc
  apply seg_spec hc.1.2 _ (mid_lt p hv) hc.2
  rw [rzero,← Rat.cast_le (K:=ℝ),Rat.cast_zero,middle_eq]
  exact le_trans (val_nn p.x) hv.valid.xt.le
end C94.Temporal.Speed
