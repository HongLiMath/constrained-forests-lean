import PrefixLottery
/-! Only edges with positive joint weight at this child can be credited to its purchase. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def targets := (H.ordList L a).filter fun q =>
  coveredBy q.top o.child && decide (0 < H.joint d M L a q S o)
def aim := outWing M S o (H.splitLabel d M L a S q)
def aimBit (r : Branch I.n) (e : Link I) := e.across (H.aim d M L a r S o)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

omit t h in
theorem targeted_iff : q ∈ H.targets d M L a S o ↔
    q ∈ H.ordList L a ∧ sub q.top o.child ∧ 0 < H.joint d M L a q S o := by
  simp [targets,covered_iff]

omit t h in
theorem target_asc (ho : o ∈ rises (H.sourceBook L a)) (hq : q ∈ H.targets d M L a S o) :
    o ∈ ascent (H.sourceBook L a) q :=
  List.mem_filter.mpr ⟨ho,covered_iff.mpr (targeted_iff.mp hq).2.1⟩

theorem target_low (ho : o ∈ rises (H.sourceBook L a)) (hq : q ∈ H.targets d M L a S o) :
    o.parent ∈ H.ordList L a ∧ H.cleanAt d M L a S o.parent.top=true ∧
    q ∈ H.lowEdges d M L a S o.parent.top ∧ H.oppositeMass d M L a q S o ≤ traceLimit :=
  t.joint_pos h (targeted_iff.mp hq).1 (target_asc ho hq) (targeted_iff.mp hq).2.2

theorem target_trace (ho : o ∈ rises (H.sourceBook L a)) (hq : q ∈ H.targets d M L a S o) :
    H.plainTrace d M L a S q o.child ≤ traceLimit :=
  Rat.le_trans (t.trace_le h _ _) (Rat.le_trans (t.aug_mono h (t.joined.step_sub ho))
    (low_iff.mp (t.target_low h ho hq).2.2.1).2.2)

include hi
theorem target_order (ho : o ∈ rises (H.sourceBook L a))
    (hq : q ∈ H.targets d M L a S o) (hr : r ∈ H.targets d M L a S o) :
    sub (H.aim d M L a q S o) (H.aim d M L a r S o) ∨
    sub (H.aim d M L a r S o) (H.aim d M L a q S o) :=
  t.small_nested h hi (t.target_low h ho hq).1 (rises_iff.mp ho).2
    (targeted_iff.mp hq).1 (targeted_iff.mp hq).2.1
    (targeted_iff.mp hr).1 (targeted_iff.mp hr).2.1
    (t.target_trace h ho hq) (t.target_trace h ho hr)
    (t.target_low h ho hq).2.2.2 (t.target_low h ho hr).2.2.2
    ((show ∀ a : Rat, 10000*a ≤ 1 → 8*a ≤ 1 by intros;grind) _ trace_tiny)

end Sampled
end ConstrainedForest.Instance.TrailSystem
