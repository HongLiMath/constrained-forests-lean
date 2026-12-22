import TraceAccount
/-! Couple all 64 positive records to one and the same side opposite the parent representative. -/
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

theorem binary_mass (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q)
    (hp : 0 < H.binaryWeight d M L a j q S o) :
    let v := H.oppositeMass d M L a q S o
    v < etaAt j ∧ betaAt j*H.binaryWeight d M L a j q S o ≤ v ∧
    H.augTrace d M L a S q o.parent.top ≤ traceLimit := by
  obtain ⟨hb,_,hx,hy⟩ := t.binary_pos h ho hp
  have he := t.port_step h hq ho hb
  have hz := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (t.binary_le h j ho)
    (Rat.le_of_lt (beta_pos j))) (meter_increment j (t.asc_mono h ho))
  exact (show ∀ x y a b c r v : Rat, x < b → y < x+a → y=x+v → c ≤ y-x → b+a ≤ r →
    v < a ∧ c ≤ v ∧ y ≤ r by intros;grind) _ _ _ _ _ _ _ hx hy he hz (step_room j)

theorem joint_bound (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q) :
    H.joint d M L a q S o ≤ 25/24 ∧
    minBeta*H.joint d M L a q S o ≤ 2*H.oppositeMass d M L a q S o := by
  have hn : 0 ≤ H.oppositeMass d M L a q S o := h.source_nonneg _ _
  apply joint_weight hn
  · intro j _
    by_cases hp : 0 < H.binaryWeight d M L a j q S o
    · exact (t.binary_mass h hq ho hp).2.1
    rw [Rat.le_antisymm (Rat.not_lt.mp hp) (t.binary_nn h j ho),Rat.mul_zero]
    exact hn
  · exact fun j _ => Rat.le_trans (t.binary_le h j ho) (t.progress_one h hq j ho)
  · exact fun _ _ hp => (t.binary_mass h hq ho hp).1

theorem joint_pos (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q)
    (hp : 0 < H.joint d M L a q S o) :
    o.parent ∈ H.ordList L a ∧ H.cleanAt d M L a S o.parent.top=true ∧
    q ∈ H.lowEdges d M L a S o.parent.top ∧ H.oppositeMass d M L a q S o ≤ traceLimit := by
  obtain ⟨j,_,hj⟩ := rs_pos hp
  obtain ⟨hb,hc,_⟩ := t.binary_pos h ho hj
  obtain ⟨hv,_,hy⟩ := t.binary_mass h hq ho hj
  have hs := sub_trans (ascent_iff.mp ho).2.2 (t.joined.step_sub (List.mem_filter.mp ho).1)
  exact ⟨ordinary_iff.mpr ⟨(ascent_iff.mp ho).1,hb⟩,hc,low_iff.mpr ⟨hq,hs,hy⟩,
    (show ∀ a b v d : Rat, 0 < a → v < b → a+b ≤ d → v ≤ d by intros;grind)
     _ _ _ _ (beta_pos j) hv (step_room j)⟩
#print axioms joint_bound

end Sampled
end ConstrainedForest.Instance.TrailSystem
