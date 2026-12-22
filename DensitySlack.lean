import DenseChoice
/-! Uniform density room for prescribing trees, and the cost of optimizing locally. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

def Room (w : α → α → Rat) (S : List α) (t : Rat) :=
  ∀ U, Subfamily S U → 2 ≤ U.length → U.length < S.length →
    density w U + t ≤ density w S

theorem cast_many (hh : 2 ≤ U.length) : 2 ≤ (U.length:Rat) := by
  exact_mod_cast hh
theorem cast_less (hh : U.length < S.length) : (U.length:Rat)+1 ≤ (S.length:Rat) := by
  have := Rat.natCast_le_natCast.mpr (show U.length+1 ≤ S.length from hh)
  rwa [Rat.natCast_add,Rat.natCast_ofNat] at this

theorem density_eq (hm : 2 ≤ U.length) (w : α → α → Rat) :
    density w U * (2*((U.length:Rat)-1)) = vol w U U :=
  Rat.div_mul_cancel (by have := cast_many hm; grind)

theorem Selected.slack (p : Selected V w t S) (ht : 0 ≤ t) : Room w S t := by
  intro U hu hm hl
  have h1 := p.best U (p.inside.trans hu) hm
  unfold penalty at h1
  have h2 := Rat.mul_le_mul_of_nonneg_right (cast_less hl) ht
  rw [Rat.add_mul,Rat.one_mul] at h2
  grind

theorem Selected.loss (p : Selected V w t S) (hd : V.Nodup) (ht : 0 ≤ t) :
    density w V ≤ density w S + (V.length:Rat)*t := by
  have h1 := p.best V ⟨hd,whole _⟩ (Nat.le_trans p.many p.inside.size)
  unfold penalty at h1
  have h2 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=S.length)) ht
  grind

theorem total_excess (h : α → Rat) (S : List α) :
    rs S (fun x => h x-2) = rs S h - (S.length:Rat)*2 := by
  rw [rs_sub,rs_const]
theorem density_identity (hm : 2 ≤ S.length) (h : α → Rat) (w : α → α → Rat) :
    cut h w S - 2 =
      rs S (fun x => h x-2) + (1-density w S)*(2*((S.length:Rat)-1)) := by
  rw [cut,total_excess,←density_eq hm]
  grind
end ConstrainedForest.Cuts
