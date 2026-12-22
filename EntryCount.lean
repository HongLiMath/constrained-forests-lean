import VisitMean
/-! After fixing the variables the crossing count equals the number of open tree edges. -/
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

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M)) (hn : ConvexRecovery N)
include t

theorem strand_count (ha : IsBlock H.P (H.sourceBook L a) A) (hr : r ∈ H.sourceBook L a) :
    rs (strand (H.coarseBott d) (localEdges M S) r) (fun i => ind (straddles A i)) =
    ind (superior A r)*arrivals (S r) A := by
  have ht : rs (r.kids.flatMap (atTip (H.coarseBott d))) (fun i => ind (straddles A i))=0 := by
    apply rs_eq_zero
    intro i hi
    obtain ⟨B,hb,he⟩ := List.mem_flatMap.mp hi
    rw [t.joined.no_tip_cross ha (.inr ⟨_,hr,hb⟩) he];rfl
  rw [strand,rs_append,ht,Rat.add_zero,localEdges,rs_map,arrivals,←rs_smul]
  apply rs_congr
  intro e he
  rw [←t.across_graph hr he A]
  cases hc : e.across A with
  | false => rw [show ind false=0 by rfl,Rat.mul_zero]
  | true => rw [t.superior_cross ha hr he hc,ind_true,Rat.one_mul]

theorem tree_count (ha : IsBlock H.P (H.sourceBook L a) A)
    (he : ∀ r ∈ H.sourceBook L a, m r=pure (S r)) :
    ((openEdges (H.sampleTree d M L a S) A).length:Rat)=flowIn (H.seniors L a A) A m := by
  have ht : rs (atTip (H.coarseBott d) H.P) (fun i => ind (straddles A i))=0 :=
    rs_eq_zero fun _ hi => by rw [t.joined.no_tip_cross ha (.inl rfl) hi];rfl
  rw [openEdges,←rs_ind,sampleTree,frame,rs_append,ht,Rat.zero_add,rs_flat,
    flow_draw (S:=S) (fun _ hr => he _ (senior_in _ hr)),seniors,rs_filter]
  exact rs_congr fun _ hr => t.strand_count ha hr

omit t in
theorem count_large {l : Nat} (hl : ¬ l ≤ 4096) : 1 ≤ (1/4096:Rat)*(l:Rat) := by
  have hf : (4096:Rat) ≤ (l:Rat) := Rat.natCast_le_natCast.mpr (show 4096 ≤ l by omega)
  exact Rat.le_trans (show (1:Rat) ≤ (1/4096)*4096 by decide +kernel)
    (Rat.mul_le_mul_of_nonneg_left hf (by decide +kernel))

theorem sparse_paid (ha : IsBlock H.P (H.sourceBook L a) A)
    (he : ∀ r ∈ H.sourceBook L a, m r=pure (S r)) :
    ind (!H.sparseAt d M L a S A) ≤ (1/4096)*flowIn (H.seniors L a A) A m := by
  rw [←t.tree_count ha he,sparseAt]
  all_goals
    by_cases hx : (openEdges (H.sampleTree d M L a S) A).length ≤ 4096
    · rw [decide_eq_true hx]
      exact Rat.mul_nonneg (show (0:Rat)≤1/4096 by decide +kernel) Rat.natCast_nonneg
    · rw [decide_eq_false hx]
      exact count_large hx

end Sampled
end ConstrainedForest.Instance.TrailSystem
