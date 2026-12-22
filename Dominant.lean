import EnteringSources
/-! The significant exterior source at an ordinary parent and the numerical room at each level. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def strongSources := (H.sourceBook L a).filter fun r =>
  decide (r≠o.parent) && decide (1-tauAt j ≤ H.sourceCut d M r o.child)
def spread := (H.strongSources d M L a j o).isEmpty
def lead := (H.strongSources d M L a j o).headD o.parent

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

theorem heavy_iff : r ∈ H.strongSources d M L a j o ↔
    r ∈ H.sourceBook L a ∧ r≠o.parent ∧ 1-tauAt j ≤ H.sourceCut d M r o.child := by
  simp [strongSources]

theorem spread_iff : H.spread d M L a j o=true ↔
    ∀ r ∈ H.sourceBook L a, r≠o.parent → H.sourceCut d M r o.child < 1-tauAt j := by
  rw [spread,List.isEmpty_iff]
  constructor
  · intro he r hr hn
    exact Rat.not_le.mp fun hh => by
      have hm := heavy_iff.mpr ⟨hr,hn,hh⟩
      rw [he] at hm;contradiction
  · intro hh
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨hm,hn,hv⟩ := heavy_iff.mp hr
    exact Rat.not_le.mpr (hh r hm hn) hv

theorem main_source (hd : H.spread d M L a j o=false) :
    H.lead d M L a j o ∈ H.strongSources d M L a j o := by
  unfold lead
  unfold spread at hd
  cases he : H.strongSources d M L a j o <;> simp_all

theorem sub_unit (hj : j ∈ levels) : 1000000000*uPower 90 ≤ betaAt j := by
  have he := up_gap (by decide : 1 < 90)
  rw [up_one] at he
  exact Rat.le_trans he (level_unit hj)

theorem tau_tiny (j : Nat) : 10000*tauAt j ≤ 1 :=
  (show ∀ x : Rat, 40000*(4096*x) ≤ 1 → 10000*(4*x) ≤ 1 by intros;grind) _ (eta_cap j)

theorem heavy_pos (j : Nat) : 0 < 1-tauAt j :=
  (show ∀ x : Rat, 10000*x ≤ 1 → 0 < 1-x by intros;grind) _ (tau_tiny j)

theorem trace_room (hj : j ∈ levels) : 10*(betaAt j+tauAt j+10*uPower 90) < etaAt j :=
  (show ∀ x u : Rat, 0 < x → 1000000000*u ≤ x → 10*(x+4*x+10*u)<4096*x by intros;grind)
    _ _ (beta_pos j) (sub_unit hj)
end ConstrainedForest.Instance.TrailSystem
