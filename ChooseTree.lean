import OnSchedule
/-! A deterministic choice of a common tree. The algorithm has no access to the comparison price or to W. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

def treePriority : Rat := 64*(1/uPower 40)
def expectedBill (m : BlendLaw I) :=
  rs (H.sourceBook L a) (fun q => (m q).mean (fun xs => rs xs (Link.ticket H d)))
def startPrice (m : BlendLaw I) := treePriority*H.expectedBill d L a m
def selectionLaw := complete (H.sourceBook L a) srcRank (H.sourceLaw d M L a N)
  (H.billing d M L a false) (H.billing d M L a true) [] (H.startPrice d L a)
def chooseTree := readOut [] (H.selectionLaw d M L a N)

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

omit g h hi hn in
theorem start_affine (H : I.TrailSystem) (d : Table I.n) (L : Book I.n) (a : I.Cut → Bool) :
    AffineOn (H.sourceBook L a) (H.startPrice d L a) :=
  (AffineOn.sum (H.sourceBook L a)
    (F:=fun r (m : BlendLaw I) => (m r).mean (fun xs => rs xs (Link.ticket H d)))
    (fun _ _ => AffineOn.one _ _ _)).scale _

omit g h hi hn in
theorem drift_total (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (L : Book I.n)
    (a : I.Cut → Bool) (m m' : BlendLaw I) :
    rs (H.sourceBook L a) (drift (H.billing d M L a false) (H.billing d M L a true) [] m m') =
      H.fees d M L a (readOut [] m') m' - H.fees d M L a (readOut [] m') m := by
  unfold drift
  rw [rs_add,rs_sub,rs_sub,←billing_eq,←billing_eq]
  exact (show ∀ x y z w : Rat, (x-y)+(z-w)=x+z-(y+w) by intros;grind) _ _ _ _

theorem selection :
    let S := H.chooseTree d M L a N
    let m := H.selectionLaw d M L a N
    H.Sampled d M L a W S ∧ (∀ r ∈ H.sourceBook L a, m r=pure (S r)) ∧
      treePriority*H.sampleBill d L a S +
        (H.fees d M L a S m - H.fees d M L a S (H.sourceLaw d M L a N)) ≤
      H.startPrice d L a (H.sourceLaw d M L a N) := by
  have hv : ∀ r ∈ H.sourceBook L a, (H.sourceLaw d M L a N r).Valid :=
    fun _ hr => (g.source_packed h hi hn hr).valid
  obtain ⟨hs,he,hu⟩ := complete_bound (X:=H.sourceBook L a) g.plan.regional_layout.unique hv (g.timely h hi hn false)
    (g.timely h hi hn true) (start_affine H d L a) []
  refine ⟨g.from_draw h hi hn hs,he,?_⟩
  rw [drift_total] at hu
  have hw : H.startPrice d L a (H.selectionLaw d M L a N) =
      treePriority*H.sampleBill d L a (H.chooseTree d M L a N) := by
    unfold startPrice expectedBill sampleBill chooseTree selectionLaw
    congr 1
    exact rs_congr fun r hr => by rw [he r hr,mean_pure]
  change H.startPrice d L a (H.selectionLaw d M L a N) + _ ≤ _ at hu
  rw [hw] at hu
  exact hu

#print axioms selection

end Prepared
end ConstrainedForest.Instance.TrailSystem
