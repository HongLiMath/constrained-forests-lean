import ZeroComparison
/-! The two shores in a block. Capacities from the exterior count the extra vertex. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

def wing (A X : I.Cut) (b : Bool) : I.Cut := fun x => A x && (X x == b)
def lands (A U : I.Cut) (x y : Node I.n) :=
  (up A x && up U x && !up A y) || (up A y && up U y && !up A x)
def hitInside (A X : I.Cut) (x y : Node I.n) := both A x y && (up X x != up X y)
def internalCut (A X : I.Cut) := evaluate (H.market d M)
  (fun x y => ind (hitInside A X x y))
def arrival (A U : I.Cut) := evaluate (H.market d M)
  (fun x y => ind (lands A U x y))

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

theorem wing_iff : wing A X b x=true ↔ A x=true ∧ X x=b := by simp [wing]
theorem up_wing : up (wing A X b) p=true ↔ up A p=true ∧ up X p=b := by
  cases p with
  | none => simp [up]
  | some x => exact wing_iff
theorem wing_sub (A X : I.Cut) (b : Bool) : sub (wing A X b) A := fun _ h => (wing_iff.mp h).1
theorem wing_disj (A X : I.Cut) (b : Bool) : disj (wing A X b) (wing A X (!b)) := by
  intro x hx
  have := (wing_iff.mp hx).2
  simp [wing,this]
theorem wing_union (A X : I.Cut) (b : Bool) : cup (wing A X b) (wing A X (!b))=A := by
  funext x
  simp only [wing,cup]
  cases A x <;> cases X x <;> cases b <;> rfl

theorem lands_iff : lands A U p l=true ↔
    (up A p=true ∧ up U p=true ∧ up A l=false) ∨
    (up A l=true ∧ up U l=true ∧ up A p=false) := by
  simp [lands,and_assoc]
theorem hitInside_iff : hitInside A X p l=true ↔
    up A p=true ∧ up A l=true ∧ up X p≠up X l := by
  simp [hitInside,Strata.both,and_assoc]
theorem internal_wing (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (A X : I.Cut) (b : Bool) :
    H.internalCut d M A X = H.shared d M (wing A X b) (wing A X (!b)) := by
  unfold internalCut shared
  congr 1
  funext x y
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [hitInside_iff,joins,Bool.or_eq_true,Bool.and_eq_true,up_wing]
  cases b <;> grind
end ConstrainedForest.Instance.TrailSystem
