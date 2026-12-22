import PartBranch
/-! A concrete spanning tree inside each connected part. The input
may have duplicate links or no links at all. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
def partLinks (P : Position I) :=
  (H.allowed d M q).filter fun i => i.localAt (q.restrictTo P)
def partTree (P : Position I) :=
  (ends M).greedy (H.partLinks d M q P) (fun _ => 0) (q.restrictTo P).classes
def spliceForest (Z : List (Position I)) :=
  (leftover q.kids Z::Z).flatMap (H.partTree d M q)
def largeChoice := H.spliceForest d M q (H.releases d M xs q N)
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}

variable {Z : List (Position I)}

structure PartTree (I : Instance) (P : Position I) (es : List (Link I))
    (q : Branch I.n) (S : List (Link I)) : Prop where
  unique : S.Nodup
  used : InSet es S
  owned : ∀ e ∈ S, e.localAt (q.restrictTo P) = true
  joins : Joins P (kidGraph P S)
  size : (S.length:Rat)+1 = P.length

theorem partTree_spec (hl : q.Legal) (hs : Subfamily q.kids P)
    (hn : ∃ a, a ∈ P) (hj : Joins P (H.availableGraph d M q)) :
    PartTree I P (H.allowed d M q) q (H.partTree d M q P) := by
  let r := q.restrictTo P
  have hd : Division r.top r.kids := hl.limit hs
  obtain ⟨A,ha⟩ := hn
  obtain ⟨a,hu⟩ := hd.live A ha
  have hp := part_support M hd (H.allowed d M q)
  have hh := connects_part M hd (induced_kids (q:=q) hj)
  have ht := Ends.greedy_spec hp hh (fun _ => 0)
  have he : ∀ i ∈ H.partTree d M q P, i.localAt r = true :=
    fun _ hi => (List.mem_filter.mp (ht.mem _ hi).1).2
  refine ⟨ht.unique,fun _ hi => (List.mem_filter.mp (ht.mem _ hi).1).1,he,?_,?_⟩
  · by_cases hm : 2 ≤ P.length
    · exact graph_joins (hl.restrict hs hm) he ht.spans
    intro X _ B hb C hc
    by_cases hbe : B=C
    · rw [hbe]
    · exact False.elim (hm (Subfamily.pair hb hc hbe).size)
  · have hk : r.classes.rank r.top = (P.length:Rat) := by
      rw [r.classes_eq]
      exact hd.tally
    exact (ht.length hp ⟨a,hd.below _ ha _ hu⟩).trans hk

theorem ReleasePlan.part_tree (r : H.ReleasePlan d M xs q Z) (hl : q.Legal)
    (hp : P ∈ leftover q.kids Z :: Z) :
    PartTree I P (H.allowed d M q) q (H.partTree d M q P) :=
  partTree_spec hl ((r.partition hl).within _ hp) ((r.partition hl).nonempty _ hp) (r.connected hp)
end ConstrainedForest.Instance.TrailSystem
