import RegionSpend
/-! A trial only refines participants. The flag on every inserted node follows its original owner. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (q : Branch I.n) (z : Rat)

structure Participants : Prop where
  regular : ∀ q ∈ L, a q.top = true → H.bufferAt d q.p = false
  below : ∀ q ∈ L, a q.top = true → q.top ≠ H.P
  top : ∀ q ∈ L, a q.top = true → Strata.excess (H.market d M) q.top ≤ z
  children : ∀ q ∈ L, a q.top = true → ∀ A ∈ q.kids, Strata.excess (H.market d M) A ≤ z

def later (D : Branch I.n → Book I.n) (A : I.Cut) :=
  L.any fun q => a q.top && (D q).any fun r => decide (r.top=A)

def trialBook (D : Branch I.n → Book I.n) :=
  regions H.P (Strata.splice H.P L D) (later L a D)

structure TrialPlan (D : Branch I.n → Book I.n) : Prop where
  pass : Refining (H.coarseBott d) H.P L D
  same : ∀ q ∈ L, a q.top = false → D q=[q]
  start : H.Participants d M L a z

variable {H d M L a q z} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {W C F w : Rat} {b : I.Cut → Bool}
    {D : Branch I.n → Book I.n}

theorem later_iff :
    later L a D A = true ↔ ∃ q ∈ L, a q.top = true ∧ ∃ r ∈ D q, r.top=A := by
  simp only [later,List.any_eq_true,Bool.and_eq_true,decide_eq_true_iff]

theorem TrialPlan.id (hc : H.Coarse d L) (hp : H.Participants d M L a z) :
    H.TrialPlan d M L a z (fun q => [q]) :=
  ⟨⟨hc,fun _ hq => Refinement.keep (hc.member _ hq).2.1⟩,fun _ _ _ => rfl,hp⟩
end ConstrainedForest.Instance.TrailSystem
