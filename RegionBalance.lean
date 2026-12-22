import RegionBorder
/-! Contracting regions preserves every telescoping sum, even with nonzero leaf values. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

open Off
variable {D : Book n} {keep : Mask n → Bool}
def changeAt (f : Mask n → Rat) (q : Branch n) := f q.top - rs q.kids f

namespace History
variable (d : History u P D)
include d
theorem fluctuation (hp : keep P = true) (f : Mask n → Rat) :
    rs (squash keep D) (changeAt f) = rs D (changeAt f) := by
  let g := fun A => rs (frontier keep D A) f
  have hg : ∀ A, ZeroOn u A → g A=f A := by
    intro A ha
    have he := (History.guide d (fun _ hx => hx)).absent A ha
    simp [g,frontier,read_empty _ _ he]
  have hh : g P=f P := by simp [g,d.keeps hp]
  have ht := d.lift_sum (fun A => g A-f A)
    (fun A _ _ ha => by dsimp only; rw [hg _ ha]; grind)
  dsimp only at ht
  have h0 : rs D (changeAt g) = rs D (changeAt f) := by
    have he : rs D (fun q => g q.top - f q.top - rs q.kids (fun A => g A-f A)) =
        rs D (changeAt g) - rs D (changeAt f) := by
      rw [← rs_sub]
      apply rs_congr
      intro q _
      rw [rs_sub,changeAt,changeAt]
      grind
    rw [he,hh] at ht
    grind
  rw [squash,rs_flat,← h0]
  apply rs_congr
  intro q hq
  have hx : rs q.kids g = rs (widen keep D q).kids f := by
    rw [widen]
    exact (rs_flat _ _ _).symm
  rw [squashRow,changeAt,hx,show g q.top = _ from congrArg (fun l => rs l f) (d.front_eq hq keep)]
  cases he : keep q.top <;> simp [changeAt,widen] <;> grind

theorem regions_owner (a : Mask n → Bool) (x y : Node n) :
    rs (regions P D a) (fun r => ind (r.owns x y)) = rs D (fun q => ind (q.owns x y)) := by
  let f := fun A : Mask n => ind (both A x y)
  exact (rs_congr fun _ hr => ((d.regional a).member _ hr).2.1.both_sum x y).trans
    ((d.fluctuation (keep:=border P D a) (border_iff.mpr (.inl rfl)) f).trans
      (rs_congr fun _ hq => ((d.member _ hq).2.1.both_sum x y).symm))
end History
end ConstrainedForest.Strata
