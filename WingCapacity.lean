import Wings
/-! Exterior capacities add on disjoint sets. The exterior node is retained at the top. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

theorem arrives_all (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (A : I.Cut) :
    H.arrival d M A A=H.bar d M A := by
  rw [←market_cut,arrival]
  congr 1
  funext x y
  unfold lands
  cases up A x <;> cases up A y <;> rfl

theorem arrival_cup (hs : disj U V) :
    H.arrival d M A (cup U V)=H.arrival d M A U+H.arrival d M A V := by
  unfold arrival
  rw [←eval_add]
  congr 1
  funext x y
  have hx := up_disj hs x
  have hy := up_disj hs y
  have hw : lands A (cup U V) x y = (lands A U x y || lands A V x y) := by
    apply Bool.eq_iff_iff.mpr
    simp only [lands_iff,up_cup,Bool.or_eq_true]
    grind
  rw [hw]
  cases hu : lands A U x y <;> cases hv : lands A V x y <;> first | decide +kernel | skip
  rw [lands_iff] at hu hv
  grind

theorem arrives_split (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (A X : I.Cut) (b : Bool) :
    H.arrival d M A (wing A X b)+H.arrival d M A (wing A X (!b))=H.bar d M A := by
  rw [←arrival_cup (wing_disj _ _ _),wing_union,arrives_all]

theorem wing_degree (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (A X : I.Cut) (b : Bool) :
    H.bar d M (wing A X b)=H.internalCut d M A X + H.arrival d M A (wing A X b) := by
  rw [←market_cut,internalCut,arrival,←eval_add]
  congr 1
  funext x y
  have hr (i : Node I.n) : up (wing A X b) i=(up A i && (up X i == b)) := by
    apply Bool.eq_iff_iff.mpr
    simp [up_wing]
  simp only [hr,hitInside,Strata.both,lands]
  cases up A x <;> cases up A y <;> cases up X x <;> cases up X y <;> cases b <;> decide +kernel
end ConstrainedForest.Instance.TrailSystem
