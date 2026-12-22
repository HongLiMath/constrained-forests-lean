import CountChildren
/-! Other edges of a common class inherit the low trace in either child of the deepest witness. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def cleanKids (r : Branch I.n) := r.kids.all (H.cleanAt d M L a S)
def PairWitness (G : Graph I.Vertex) (r : Branch I.n) (i : Rise I.n) :=
  r ∈ H.ordList L a ∧ i ∈ ascent (H.sourceBook L a) r ∧ i.parent ∈ H.ordList L a ∧
  H.cleanKids d M L a S i.parent=true ∧ H.augTrace d M L a S r i.child ≤ traceLimit ∧
  H.WitnessAt d M L a S G r i.parent.top

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

variable {G : Graph I.Vertex} {label : List Bool} {k₀ : Nat}

omit t h in
theorem distinct_owners (hp : R.Pairwise (fun q r => ¬H.SamePrefix d M L a S q r)) :
    R.Nodup := by
  apply List.Pairwise.imp _ hp
  intro q r hh he
  subst r
  exact hh (sameTone.self H.need_local _)

theorem low_descend (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q)
    (hr : r ∈ H.sourceBook L a) (ha : A ∈ r.kids) (hs : sub q.top A)
    (hm : ConstrainedForest.mass r.top ≤ ConstrainedForest.mass o.parent.top)
    (ht : H.augTrace d M L a S q o.child ≤ traceLimit) :
    q ∈ H.lowEdges d M L a S A := by
  have hy := sub_trans hs ((t.joined.member _ hr).2.1.below _ ha)
  have hx := t.ancestors hq (t.joined.is_block hr) (t.joined.is_block (ascent_iff.mp ho).1)
    hy (t.joined.step_top ho) hm
  have hu := t.joined.step_inside (ordinary_iff.mp hq).1 ho hr ha hs hx
  exact low_iff.mpr ⟨hq,hs,Rat.le_trans (t.aug_mono h hu) ht⟩

include hi
theorem five_below (ht : I.Tested s.y (H.inkRows d M)) (hr : r ∈ H.ordList L a)
    (hc : H.cleanKids d M L a S r=true)
    (hs : ∀ q ∈ R, q ∈ H.ordList L a ∧ sub q.top r.top)
    (hl : ∀ q ∈ R, ∃ o ∈ ascent (H.sourceBook L a) q,
      ConstrainedForest.mass r.top ≤ ConstrainedForest.mass o.parent.top ∧
      H.augTrace d M L a S q o.child ≤ traceLimit)
    (hp : R.Pairwise (fun q u => ¬H.SamePrefix d M L a S q u)) : R.length ≤ 5 := by
  have hr' := (ordinary_iff.mp hr).1
  have h0 := t.joined.count_children hr' (distinct_owners hp)
    (fun q hq => ⟨(ordinary_iff.mp (hs q hq).1).1,(hs q hq).2⟩) 2
  rw [t.ord_len hr] at h0
  apply h0
  intro A ha
  refine low_clean t h hi ht (.inr ⟨_,hr',ha⟩) (List.all_eq_true.mp hc A ha)
    ?_ (hp.filter _)
  intro q hq
  obtain ⟨hq,hu⟩ := List.mem_filter.mp hq
  obtain ⟨o,ho,hm,hz⟩ := hl _ hq
  exact t.low_descend h (hs _ hq).1 ho hr' ha (covered_iff.mp hu) hm hz

end Sampled
end ConstrainedForest.Instance.TrailSystem
