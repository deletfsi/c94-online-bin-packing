module
-- Interface between the exact table and the compressed integer subproblems.
public import C94.Lift

@[expose] public section

namespace C94.Temporal.Reduced
open Classical C94.Cert Num
noncomputable section

def CoveredBy (p : Record) (hp : p ∈ records.flat) (b : Parcel) : Prop :=
  let a := which p (Tree.all_valid records_ok p hp)
  p.y = b.y ∧ Covers b.whole (Menu.whole a) (Menu.density a) ∧
    Covers b.gap (Menu.gap a) (Menu.density a)

def Coverage (bs : List Parcel) : Prop :=
  ∀ p, ∀ hp : p ∈ records.flat, ∃ b ∈ bs, CoveredBy p hp b

theorem from_coverage {bs : List Parcel} (hbs : bs.all Parcel.ok = true) (hc : Coverage bs) :
    (∀ I, IsPacking I (c94.packing I)) ∧ c94.AdditiveBound R 12350 ∧
      Constant94a.C94 ≤ (R : EReal) := by
  apply finite_reduction _ _ linked
  intro r hr
  have hcut := breaks_verified hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have hv := Tree.all_valid records_ok p hp
  obtain ⟨b,hb,hy,hw,hg⟩ := hc p hp
  have h := List.all_eq_true.mp hbs b hb
  rw [Parcel.ok,Bool.and_eq_true] at h
  refine ⟨hv.lt,hv.high,hcut,hv.valid,which p hv,chosen_open p hv,?_,?_⟩
  · simpa only [Nat.cast_one,div_one,Nat.cast_zero] using lift _ _ _ 1 1 0 (by omega) h.1 hw
  · have he : p.row.y = val b.y := congrArg val hy
    rw [he]
    simpa only [val,Nat.cast_one,Nat.cast_add] using
      lift _ _ _ b.y.1 (b.y.2+1) 1 (by omega) h.2 hg

end
end C94.Temporal.Reduced
