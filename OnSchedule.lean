import PhaseSum
/-! At both registration times the concrete test bills meet all hypotheses of the sweep theorem. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : ConvexRecovery N)
include g h hi hn

theorem from_draw (hs : Law.Draw (H.sourceBook L a) (H.sourceLaw d M L a N) S) :
    H.Sampled d M L a W S := by
  apply g.sampled h hi hn
  intro r hr
  obtain ⟨z,hz,he⟩ := hs r hr
  exact ⟨z,hz,he.symm⟩

theorem timely (b : Bool) :
    Timely (H.sourceBook L a) srcRank (H.sourceLaw d M L a N) b (H.billing d M L a b) := by
  constructor
  · intro r _ S hs
    have t := g.from_draw h hi hn hs
    exact tabulate_affine H L a r (G₀:=fun j q o => H.phaseFee d M L a j q S o b)
      (fun j q o => t.phase_affine j q o b)
  · intro r hr S S' hs hs' hw
    have t := g.from_draw h hi hn hs
    have t' := g.from_draw h hi hn hs'
    funext m
    unfold billing
    apply tabulate_eq hr
    intro j _ q hq o ho he
    subst r
    rw [t.known_phase h t' hq ho hw j]
  · intro r hr S hs m hw
    have t := g.from_draw h hi hn hs
    unfold billing
    apply tabulate_eq hr
    intro j _ q _ o ho he
    subst r
    exact t.fresh_phase (List.mem_filter.mp ho).1 hw j q

#print axioms timely

end Prepared
end ConstrainedForest.Instance.TrailSystem
