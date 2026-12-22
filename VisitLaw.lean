import SeniorVisits
/-! Affineness, locality and fixed values of visits and crossing counts. -/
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

theorem visit_affine (Q : Book I.n) (hd : R.Nodup) (U : I.Cut) :
    AffineOn Q (visit R U) :=
  (AffineOn.const Q 1).sub (AffineOn.limited Q hd _)

theorem flow_affine (Q R : Book I.n) (U : I.Cut) :
    AffineOn Q (flowIn R U) := by
  unfold flowIn
  exact AffineOn.sum R (F:=fun r m => (m r).mean (fun xs => arrivals xs U))
    (fun r _ => AffineOn.one Q r _)

theorem visit_eq (he : ∀ r ∈ R, m r=m' r) (U : I.Cut) :
    visit R U m=visit R U m' := by
  rw [visit,visit,bypass,bypass,miss_congr he]

theorem flow_eq (he : ∀ r ∈ R, m r=m' r) (U : I.Cut) :
    flowIn R U m=flowIn R U m' := rs_congr fun r hr => by rw [he r hr]

theorem visit_draw (he : ∀ r ∈ R, m r=pure (S r)) (U : I.Cut) :
    visit R U m=ind (contact S R U) := miss_fixed he (fun _ xs => hasEntry xs U)

theorem flow_draw (he : ∀ r ∈ R, m r=pure (S r)) (U : I.Cut) :
    flowIn R U m=rs R (fun r => arrivals (S r) U) :=
  rs_congr fun r hr => by rw [he r hr,mean_pure]

theorem visit_flow (hv : ∀ r ∈ R, (m r).Valid) (U : I.Cut) :
    visit R U m ≤ flowIn R U m := by
  have ht := miss_lower hv (fun _ xs => hasEntry xs U)
  refine Rat.le_trans (show 1-bypass R U m ≤ rs R (fun r => (m r).event
    (fun xs => hasEntry xs U)) from
      (show ∀ a b : Rat, 1-a≤b → 1-b≤a by intros;grind) _ _ ht) ?_
  exact rs_mono fun r hr => (hv r hr).mono (fun i _ => any_count i.val (fun e => e.across U))

theorem clean_paid (t : H.Sampled d M L a W S) (ha : IsBlock H.P (H.sourceBook L a) A)
    (hs : sub U A) (he : ∀ r ∈ H.sourceBook L a, m r=pure (S r)) :
    ind (!emptyPort (H.sampleTree d M L a S) A U) ≤ visit (H.seniors L a A) U m := by
  rw [visit_draw (S:=S) (fun r hr => he r (senior_in _ hr))]
  exact ind_mono fun hx => t.exterior_visit ha hs (Bool.not_eq_true' _ |>.mp hx)
end ConstrainedForest.Instance.TrailSystem
