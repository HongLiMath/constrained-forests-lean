import WingBounds
/-! Two-sided estimates for exterior mass and for the degree of an individual shore. -/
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

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h hi

theorem wings (hq : q ∈ H.ordList L a)
    (ha : IsBlock H.P (H.sourceBook L a) A) (hs : sub q.top A) (b : Bool)
    (ht : H.plainTrace d M L a S q A ≤ τ) :
    let U := wing A (H.splitLabel d M L a S q) b
    1-τ-uPower 90 ≤ H.arrival d M A U ∧
    H.arrival d M A U ≤ 1+τ+2*uPower 90 ∧ H.bar d M U ≤ 2+2*τ+3*uPower 90 := by
  have h1 := t.outside_lower h hq (t.joined.subset_block ha) hs b
  have h2 := t.outside_lower h hq (t.joined.subset_block ha) hs (!b)
  dsimp only
  rw [wing_degree]
  exact (show ∀ u m τ x y z r : Rat, x-m ≤ τ → 1-(x-m)-u ≤ y → 1-(x-m)-u ≤ z →
    m ≤ 1+u → y+z=r → r ≤ 2+u →
    1-τ-u ≤ y ∧ y ≤ 1+τ+2*u ∧ x+y ≤ 2+2*τ+3*u by intros;grind)
    _ _ _ _ _ _ _ ht h1 h2 (t.rep_mass h hq).2 (H.arrives_split d M A _ b)
    (t.contains_bar h hi hq ha hs)

theorem no_three (ha : IsBlock H.P (H.sourceBook L a) A)
    (hq : q ∈ H.ordList L a) (hs : sub q.top A)
    (hu : sub U A) (hv : sub V A) (hw : sub Y A)
    (he : disj U V) (hf : disj U Y) (hg : disj V Y)
    (h1 : 1-τ-uPower 90 ≤ H.arrival d M A U)
    (h2 : 1-τ-uPower 90 ≤ H.arrival d M A V)
    (h3 : 1-τ-uPower 90 ≤ H.arrival d M A Y) (ht : 4*τ ≤ 1) : False := by
  exact (show ∀ τ u x y z r : Rat, 4*τ ≤ 1 → 1000000000*u ≤ 1 →
    1-τ-u ≤ x → 1-τ-u ≤ y → 1-τ-u ≤ z → x+y+z ≤ r → r ≤ 2+u → False by
    intros;grind) _ _ _ _ _ _ ht (up_tiny (by decide : 0 < 90)) h1 h2 h3
    (h.arrival_three hu hv hw he hf hg) (t.contains_bar h hi hq ha hs)
#print axioms wings

end Sampled
end ConstrainedForest.Instance.TrailSystem
