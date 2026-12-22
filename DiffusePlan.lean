import MissBounds
/-! A separate experiment with no dependence on the tree used for accumulation. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def diffuseList := (rises (H.sourceBook L a)).filter fun w =>
  sourceFlag L a w.parent.top && !I.f w.child && decide (H.bar d M w.child ≤ 2+uPower 90)
  && H.spread d M L a j w
def interferes (r : Branch I.n) : List (Link I) → Bool :=
  if r=o.parent then fun _ => false else fun xs => hasEntry xs o.child
def diffusePlan : HitPlan (Branch I.n) (List (Link I)) (Rise I.n) :=
  ⟨H.sourceBook L a,H.diffuseList d M L a j,fun xs => 2*rs xs (Link.ticket H d),
    fun w => -parentPrice w,interferes⟩
def diffuseDraw := (H.diffusePlan d M L a j).choose (H.sourceLaw d M L a N) []
def diffuseOK := (H.diffuseList d M L a j).filter fun w =>
  !(H.sourceBook L a).any (fun r => interferes w r (S r))
def diffuseTrial := H.twinZeros d M L a (H.diffuseDraw d M L a N j)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M)) (hn : ConvexRecovery N)
include t h hi

omit t h hi in
theorem diffuse_iff : o ∈ H.diffuseList d M L a j ↔
    o ∈ rises (H.sourceBook L a) ∧ sourceFlag L a o.parent.top=true ∧ I.f o.child=false ∧
      H.bar d M o.child ≤ 2+uPower 90 ∧ H.spread d M L a j o=true := by
  simp [diffuseList,and_assoc]

omit t h hi in
theorem diffuse_parent (ho : o ∈ H.diffuseList d M L a j) : o.parent ∈ H.ordList L a :=
  ordinary_iff.mpr ⟨(rises_iff.mp (diffuse_iff.mp ho).1).1,(diffuse_iff.mp ho).2.1⟩

include ht in
theorem post_diffuse (ho : o ∈ H.posts d M L a j S) (hs : H.spread d M L a j o=true) :
    o ∈ H.diffuseList d M L a j :=
  diffuse_iff.mpr ⟨(post_iff.mp ho).1,(ordinary_iff.mp (post_ord ho)).2,
    t.inactive_post h hi ht ho,t.post_bar h hi ho,hs⟩

omit h hi in
theorem diffuse_simple (j : Nat) : (H.diffuseList d M L a j).Nodup :=
  t.joined.rises_simple.filter _

include hn
theorem slot_valid (hr : r ∈ H.sourceBook L a) : (H.sourceLaw d M L a N r).Valid :=
  (t.prepared.source_packed h hi hn hr).valid

theorem hit_cut (hr : r ∈ H.sourceBook L a) (A : I.Cut) :
    (H.sourceLaw d M L a N r).event (fun xs => hasEntry xs A) ≤ (1+sourceSlack)*H.sourceCut d M r A := by
  have hx := (t.prepared.source_capacity h hi hn hr).event_bound (fun e => e.across A)
  simp only [Rat.mul_assoc,rs_smul] at hx
  rw [sourceCut_sum]
  refine Rat.le_trans ?_ hx
  unfold event hasEntry
  apply (t.slot_valid h hi hn hr).mono
  intro i _
  exact any_count i.val (fun e => e.across A)

theorem other_hit (hr : r ∈ H.sourceBook L a) (o : Rise I.n) :
    (H.sourceLaw d M L a N r).event (interferes o r) ≤
      if r=o.parent then 0 else (1+sourceSlack)*H.sourceCut d M r o.child := by
  unfold interferes
  split
  · change (H.sourceLaw d M L a N r).mean (fun _ => 0) ≤ 0
    rw [(t.slot_valid h hi hn hr).constant];exact Rat.le_refl
  exact t.hit_cut h hi hn hr _

end Sampled
end ConstrainedForest.Instance.TrailSystem
