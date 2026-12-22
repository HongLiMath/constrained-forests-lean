import HitChoice
/-! A polynomial sequence of choices for all binary purchases, without expanding the product distribution. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def jointPlan : HitPlan (Rise I.n) (List (Link I)) (Branch I.n) :=
  ⟨rises (H.sourceBook L a),H.ordList L a,fun l => 6*rs l (Link.ticket H d),
    Branch.p,fun q => H.markedHit d M L a q S⟩
def boughtAt := (H.jointPlan d M L a S).choose (H.buyLaw d M L a S) []
def binaryLinks := (rises (H.sourceBook L a)).flatMap (H.boughtAt d M L a S)
def binaryHits := (H.jointPlan d M L a S).earned (H.boughtAt d M L a S)
def binaryGraph := (H.binaryLinks d M L a S).map (graphEnd (ends M))
def binaryTrial := H.colorGraph d M L a S (H.binaryGraph d M L a S) (H.binaryHits d M L a S)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

theorem selected_local (ho : o ∈ rises (H.sourceBook L a)) (he : e ∈ H.boughtAt d M L a S o) : e ∈ H.localList d M o.parent := by
  have hc := (H.jointPlan d M L a S).choose_spec t.joined.rises_simple
    (fun k _ => h.buy_valid L a S k) []
  rcases h.buy_supported (hc.1 o ho) with hx|⟨f,hf,hx⟩
  · change H.boughtAt d M L a S o=[] at hx
    rw [hx] at he;contradiction
  change H.boughtAt d M L a S o=[f] at hx
  rw [hx,List.mem_singleton] at he
  exact he.symm ▸ hf

omit h in
theorem hits_sub : Subfamily (H.ordList L a) (H.binaryHits d M L a S) :=
  Subfamily.filtered t.ord_distinct _

omit t h in
theorem hit_iff : q ∈ H.binaryHits d M L a S ↔
    q ∈ H.ordList L a ∧ ∃ o ∈ rises (H.sourceBook L a),
      H.markedHit d M L a q S o (H.boughtAt d M L a S o)=true := by
  simp only [binaryHits,HitPlan.earned,HitPlan.reached,jointPlan,List.mem_filter,List.any_eq_true]

theorem selected_bound :
    6*rs (H.binaryLinks d M L a S) (Link.ticket H d) - rs (H.binaryHits d M L a S) Branch.p ≤
    6*rs (rises (H.sourceBook L a)) (fun o =>
      (H.buyLaw d M L a S o).mean (fun l => rs l (Link.ticket H d))) -
    rs (H.ordList L a) (fun q => (1-miss (rises (H.sourceBook L a))
      (H.markedHit d M L a q S) (H.buyLaw d M L a S))*q.p) := by
  have ht := ((H.jointPlan d M L a S).choose_spec t.joined.rises_simple
    (fun k _ => h.buy_valid L a S k) []).2
  rw [binaryLinks,rs_flat,←rs_smul,←rs_smul]
  unfold HitPlan.score at ht
  simpa only [jointPlan,mean_smul] using ht

end Sampled
end ConstrainedForest.Instance.TrailSystem
