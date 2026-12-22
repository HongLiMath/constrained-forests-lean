import AugmentedTrace
/-! At a binary merger, each of its links has exactly one endpoint in a specified child. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

def otherMass (A U : I.Cut) := evaluate (H.market d M)
  (fun x y => ind (!q.owns x y && lands A U x y))

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

theorem binary_port (hl : r.Legal) (hk : r.kids.length=2) (ha : A ∈ r.kids)
    (ho : r.owns p l=true) : up A p ≠ up A l := by
  obtain ⟨x,y,U,V,rfl,rfl,hu,hv,hne,hx,hy⟩ := hl.endpoints ho
  change A x ≠ A y
  rcases two_exhaust (Nat.le_of_eq hk) hu hv hne ha with rfl|rfl
  · rw [hx,hl.disjoint hv hu (Ne.symm hne) y hy];decide
  · rw [hy,hl.disjoint hu hv hne x hx];decide

theorem lands_port (hu : sub U A) (he : up A p≠up A l) :
    lands A U p l=(up U p != up U l) := by
  have hx := up_sub hu p
  have hy := up_sub hu l
  apply Bool.eq_iff_iff.mpr
  rw [lands_iff]
  simp only [bne_iff_ne]
  grind

theorem arrival_part (hl : r.Legal) (hk : r.kids.length=2) (ha : A ∈ r.kids)
    (hu : sub U A) :
    H.arrival d M A U=H.sourceCut d M r U+H.otherMass d M r A U := by
  rw [arrival,sourceCut,otherMass,←eval_add]
  congr 1
  funext x y
  cases ho : r.owns x y with
  | true => simp [lands_port hu (binary_port hl hk ha ho)]
  | false => simp
theorem port_all (hl : r.Legal) (hk : r.kids.length=2) (ha : A ∈ r.kids) :
    H.sourceCut d M r A=H.nodeMass d M r := by
  rw [sourceCut,nodeMass,Strata.load]
  congr 1
  funext x y
  cases ho : r.owns x y with
  | false => rfl
  | true => simp [bne_iff_ne.mpr (binary_port hl hk ha ho)]
end ConstrainedForest.Instance.TrailSystem
