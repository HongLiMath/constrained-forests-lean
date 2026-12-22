import RegisterRates
/-! A cleanliness failure is charged by the hit indicator. Large boundaries use their crossing counts divided by 4096. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

def lowFee (A : I.Cut) := visit (H.seniors L a A)
  (H.midLane d M L a S A (H.lowEdges d M L a S A))
def kidFee (r : Branch I.n) (m : BlendLaw I) := rs r.kids fun A => H.lowFee d M L a S A m
def recordFee (r : Branch I.n) : BlendLaw I → Rat :=
  if sourceFlag L a r.top then H.lowFee d M L a S r.top
  else fun m => (1/4096)*flowIn (H.seniors L a r.top) r.top m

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
include t

theorem low_affine (A : I.Cut) :
    AffineOn (H.sourceBook L a) (H.lowFee d M L a S A) :=
  visit_affine _ (t.senior_simple A) _

theorem kid_affine (r : Branch I.n) :
    AffineOn (H.sourceBook L a) (H.kidFee d M L a S r) :=
  AffineOn.sum r.kids (F:=H.lowFee d M L a S) (fun _ _ => t.low_affine _)

theorem record_affine (r : Branch I.n) :
    AffineOn (H.sourceBook L a) (H.recordFee d M L a S r) := by
  unfold recordFee
  split
  · exact t.low_affine _
  · exact (flow_affine _ _ _).scale _

theorem low_paid (ha : IsBlock H.P (H.sourceBook L a) A)
    (he : ∀ r ∈ H.sourceBook L a, m r=pure (S r)) :
    ind (!H.cleanAt d M L a S A) ≤ H.lowFee d M L a S A m :=
  clean_paid t ha (Corridor.mid_sub _ _ _ _ _ _ _ _) he

theorem record_paid (ho : o ∈ rises (H.sourceBook L a))
    (he : ∀ r ∈ H.sourceBook L a, m r=pure (S r)) :
    ind (!H.recordOK d M L a S o) ≤ H.recordFee d M L a S o.parent m := by
  have hp := t.joined.is_block (rises_iff.mp ho).1
  unfold recordOK recordFee
  split
  · exact t.low_paid hp he
  exact t.sparse_paid hp he

theorem kid_paid (hr : r ∈ H.sourceBook L a)
    (he : ∀ r ∈ H.sourceBook L a, m r=pure (S r)) :
    ind (!H.cleanKids d M L a S r) ≤ H.kidFee d M L a S r m := by
  have heq : (!H.cleanKids d M L a S r)=
      r.kids.any (fun A => !H.cleanAt d M L a S A) := by
    apply Bool.eq_iff_iff.mpr
    simp [cleanKids,List.any_eq_true]
  rw [heq]
  exact Rat.le_trans (any_count r.kids _) (rs_mono fun _ ha => t.low_paid (.inr ⟨_,hr,ha⟩) he)

include h hi hn
theorem low_mean (ha : IsBlock H.P (H.sourceBook L a) A) :
    H.lowFee d M L a S A (H.sourceLaw d M L a N) ≤ laneCap :=
  Rat.le_trans (t.lane_mean h hi hn ((low_lit ha).line t h) (Rat.le_of_lt trace_pos))
    (laneCap_bound (Rat.le_of_lt trace_pos) Rat.le_refl)

theorem kid_mean (hr : r ∈ H.ordList L a) :
    H.kidFee d M L a S r (H.sourceLaw d M L a N) ≤ postCap := by
  refine Rat.le_trans (rs_mono (g:=fun _ => laneCap)
    (fun _ ha => t.low_mean h hi hn (.inr ⟨_,(ordinary_iff.mp hr).1,ha⟩))) ?_
  rw [rs_const,t.ord_len hr]
  exact lane_to_post

theorem record_mean (hr : r ∈ H.sourceBook L a) :
    H.recordFee d M L a S r (H.sourceLaw d M L a N) ≤ stepCap := by
  unfold recordFee
  split
  · exact Rat.le_trans (t.low_mean h hi hn (t.joined.is_block hr)) lane_to_step
  exact pressure_step (t.flow_top h hi hn hr)

end Sampled
end ConstrainedForest.Instance.TrailSystem
