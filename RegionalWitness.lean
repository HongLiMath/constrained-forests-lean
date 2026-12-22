import RegionalSupports
/-! Witness dichotomy at the actual threshold. Cancelling the clipped final increment improves the load alternative by a factor of two. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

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
theorem regional_iff : q ∈ H.regionTargets d M L a j S ↔
    q ∈ H.ordList L a ∧ 1 ≤ 128*H.liveSum d M L a j q S := by
  simp [regionTargets]

theorem live_legal (q : Branch I.n) (j : Nat) : legal H.P (H.liveLinks d M L a j q S) := by
  intro E he
  obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp he
  exact t.aux_legal h true _ (List.mem_flatMap.mpr ⟨_,t.live_subset h hr,he⟩)

theorem live_le (hq : q ∈ H.ordList L a) (j : Nat) (X : I.Cut) :
    loadOn (H.liveLinks d M L a j q S) X ≤ loadOn (H.regionAux d M L a true) X := by
  rw [liveLinks,regionAux,loadOn,loadOn,ConstrainedForest.boundary,
    ConstrainedForest.boundary,rs_flat,rs_flat]
  apply rs_included (t.live_distinct hq j) (fun _ hr => t.live_subset h hr)
  exact fun _ hr => (t.vector_legal h (proper_region.mp hr).1 true).load X

theorem unpaid_sum (hf : H.TrailBound d) (hq : q ∈ H.ordList L a)
    (hm : ∀ v ∈ H.liveRegions d M L a j q S,
      ¬H.WitnessAt d M L a S (H.localBuys d M L a S) q v.top) :
    betaAt j * H.liveSum d M L a j q S ≤
      loadOn (H.liveLinks d M L a j q S) (H.splitLabel d M L a S q) := by
  rw [t.live_value h,←rs_smul,liveLinks,liveRegions,loadOn,
    ConstrainedForest.boundary,rs_flat,rs_map]
  apply rs_mono
  intro o ho
  obtain ⟨hu,hp⟩ := step_live.mp ho
  exact t.unpaid_rise h hf hq hu hp (hm _ (live_iff.mpr ⟨_,ho,rfl⟩))

theorem regional_witness (hf : H.TrailBound d) (hq : q ∈ H.regionTargets d M L a j S) :
    (∃ v ∈ H.liveRegions d M L a j q S,
      H.WitnessAt d M L a S (H.localBuys d M L a S) q v.top) ∨
    betaAt j ≤ 128*loadOn (H.liveLinks d M L a j q S) (H.splitLabel d M L a S q) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro hm
  obtain ⟨ho,ht⟩ := regional_iff.mp hq
  have hh := t.unpaid_sum h hf ho (j:=j) (fun v hv hw => hm ⟨_,hv,hw⟩)
  exact (show ∀ b x y : Rat, 0 < b → 1 ≤ 128*x → b*x ≤ y → b ≤ 128*y by
    intro b x y hb hx hy
    have := Rat.mul_le_mul_of_nonneg_left hx (Rat.le_of_lt hb)
    grind) _ _ _ (beta_pos j) ht hh
#print axioms regional_witness

end Sampled
end ConstrainedForest.Instance.TrailSystem
