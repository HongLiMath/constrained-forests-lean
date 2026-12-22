import GateColors
/-! An occurrence crossing both retained port unions has a surviving terminal at each end. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal BSet Planar Strata FG Off Paint
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {L : Book I.n} {a : I.Cut → Bool} {r : Branch I.n} {k j : Key I} {b c : Bool}
    {p : Trail I} {q : Tile I} {i : LineSeg I} {v w : Pin I} {s : I.Site} {y : I.Point}
    {x z u f : I.Vertex} {A B X U V : I.Cut} {D D' : Gates I} {τ t θ : Rat} {l : Nat}

open FourWay
variable {C : Pin I → Types} {γ : Rat} {E : Lines I} {δ : Bool} {Z : Fin 2 → I.Cut}

def Gates.absent (D : Gates I) (e : Link I) :=
  ind (!e.across D.leftArea)+ind (!e.across D.rightArea)
def typePaint (H : I.TrailSystem) (d : Table I.n) (r : Branch I.n) (D : Gates I)
    (A : I.Cut) (k : Key I) := tones (H.readings d r D k (A k.2))
def typeDebt (H : I.TrailSystem) (d : Table I.n) (r : Branch I.n) (D : Gates I)
    (A : I.Cut) (k : Key I) (p : Trail I) :=
  6*D.absent (.path p)+8*rs (H.arrows d k (A k.2) p) (faults (H.readings d r D k (A k.2)))

theorem absent_nn (D : Gates I) (e : Link I) : 0≤D.absent e :=
  Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)

theorem present (h : D.absent (Link.path p)<1) :
    (Link.path p).across D.leftArea=true ∧ (Link.path p).across D.rightArea=true := by
  unfold Gates.absent at h
  cases h₁ : (Link.path p).across D.leftArea <;>
    cases h₂ : (Link.path p).across D.rightArea <;> simp [h₁,h₂] at h ⊢ <;> grind

theorem anchor_change (hp : label (I:=I) p=some j) (b : Bool)
    (ha : (Link.path p).across A=true) : A (anchor j b)≠A (anchor j (!b)) := by
  obtain ⟨hx,hz⟩ := label_iff.mp hp
  change (up A p.src != up A p.dst)=true at ha
  rw [hx,hz] at ha
  have hh : A j.1 ≠ A j.2 := by simpa [up] using ha
  cases b
  · exact hh
  exact Ne.symm hh

theorem surviving (m : GatePosition A D) (hp : label (I:=I) p=some j)
    (ha : A (anchor j b)=true) (hb : A (anchor j (!b))=false)
    (hh : D.absent (Link.path p)<1) :
    (∃ i, D.left i (anchor j b)=true) ∧ (∃ i, D.right i (anchor j (!b))=true) := by
  obtain ⟨hl,hr⟩ := present hh
  have hx := anchor_change hp b hl
  have hz := anchor_change hp b hr
  have hl' : D.leftArea (anchor j (!b))=false :=
    Bool.eq_false_iff.mpr (fun h => Bool.noConfusion (hb.symm.trans (m.first _ h)))
  have hr' : D.rightArea (anchor j b)=false :=
    Bool.eq_false_iff.mpr (fun h => Bool.noConfusion ((m.second _ h).symm.trans ha))
  have h₁ : D.leftArea (anchor j b)=true := (show ∀ {b : Bool}, b≠false → b=true by decide) (fun h => hx (h.trans hl'.symm))
  have h₂ : D.rightArea (anchor j (!b))=true := (show ∀ {b : Bool}, b≠false → b=true by decide) (fun h => hz (hr'.trans h.symm))
  constructor
  · rcases Bool.or_eq_true_iff.mp h₁ with h|h
    · exact ⟨true,h⟩
    exact ⟨false,h⟩
  rcases Bool.or_eq_true_iff.mp h₂ with h|h
  · exact ⟨true,h⟩
  exact ⟨false,h⟩
end ConstrainedForest.Instance.TrailSystem
