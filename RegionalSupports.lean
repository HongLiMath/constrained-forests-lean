import QuietTally
/-! Count only positive regional steps. Their distinct parents index disjoint lists of capacity occurrences. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def liveSteps := (ascent (H.sourceBook L a) q).filter fun u =>
  decide (0 < H.regionWeight d M L a j q S u)
def liveRegions := (H.liveSteps d M L a j q S).map Rise.parent
def liveSum := rs (ascent (H.sourceBook L a) q) (H.regionWeight d M L a j q S)
def liveLinks := (H.liveRegions d M L a j q S).flatMap (H.regionVector d M L a true)
def regionTargets := (H.ordList L a).filter fun v => decide (1 ≤ 128*H.liveSum d M L a j v S)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

open Prepared
variable {G : Graph I.Vertex}
variable {w : Hop I.n} {y' x' z' : I.Vertex} {l' j' : Key I}
variable {E : Leg I.Vertex} {Z₀ : ConstrainedForest.Links I.n}

omit t h in
theorem step_live : o ∈ H.liveSteps d M L a j q S ↔
    o ∈ ascent (H.sourceBook L a) q ∧ 0 < H.regionWeight d M L a j q S o := by
  simp [liveSteps]

omit t h in
theorem live_iff : r ∈ H.liveRegions d M L a j q S ↔ ∃ o ∈ H.liveSteps d M L a j q S, o.parent=r :=
  List.mem_map

theorem live_subset (hr : r ∈ H.liveRegions d M L a j q S) : r ∈ H.regionList L a := by
  obtain ⟨o,ho,rfl⟩ := live_iff.mp hr
  obtain ⟨hm,hp⟩ := step_live.mp ho
  exact proper_region.mpr ⟨(ascent_iff.mp hm).1,(t.region_pos h hm hp).1⟩

omit h in
theorem live_distinct (hq : q ∈ H.ordList L a) (j : Nat) :
    (H.liveRegions d M L a j q S).Nodup := by
  apply List.pairwise_map.mpr
  have ht : (H.liveSteps d M L a j q S).Nodup := (t.joined.ascent_simple q).filter _
  apply ht.imp_of_mem
  intro u v hu hv hn he
  obtain ⟨hr,ha,hs⟩ := ascent_iff.mp (step_live.mp hu).1
  obtain ⟨_,hb,ht⟩ := ascent_iff.mp (step_live.mp hv).1
  have hx := same_child (t.joined.member _ hr).2.1 ha (B:=v.child) (he.symm ▸ hb) (t.ord_legal hq) hs ht
  exact hn (t.joined.step_same (List.mem_filter.mp (step_live.mp hu).1).1
    (List.mem_filter.mp (step_live.mp hv).1).1 hx)

theorem live_value (q : Branch I.n) (j : Nat) : H.liveSum d M L a j q S =
    rs (H.liveSteps d M L a j q S) (H.regionWeight d M L a j q S) := by
  rw [liveSteps,rs_filter,liveSum]
  apply rs_congr
  intro o ho
  by_cases he : 0 < H.regionWeight d M L a j q S o
  · simp [he]
  have hz := Rat.le_antisymm (Rat.not_lt.mp he) (t.region_nn h j ho)
  rw [hz,Rat.mul_zero]

end Sampled
end ConstrainedForest.Instance.TrailSystem
