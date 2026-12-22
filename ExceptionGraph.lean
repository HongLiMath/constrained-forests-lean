import TipPayment
/-! Actual support and cost of the pair of endpoint purchases for every exception. -/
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

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M)) (hn : ConvexRecovery N)
include t h hi

theorem exception_link (he : e ∈ H.exceptionBuys d M L a j S) :
    ∃ r ∈ H.sourceBook L a, e ∈ H.localList d M r := by
  obtain ⟨o,ho,hm⟩ := List.mem_flatMap.mp he
  have h1 := (List.mem_filter.mp ho).1
  refine ⟨_,(ordinary_iff.mp (post_ord h1)).1,?_⟩
  simp only [tipBuy,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl
  · exact (t.tip_link h hi h1 true).1
  · exact (t.tip_link h hi h1 false).1

theorem exception_supported (j : Nat) : Supported (verts H.P) (H.exceptionGraph d M L a j S) := by
  intro i hh
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hh
  obtain ⟨_,hr,hx⟩ := t.exception_link h hi he
  obtain ⟨h1,h2⟩ := t.link_support hr hx
  exact ⟨mem_verts.mpr h1,mem_verts.mpr h2⟩

theorem buy_room (hj : j ∈ levels) : H.Jex d M ≤ etaAt j*(μ*W) := by
  apply Rat.le_trans (t.prepared.two_prices h hi).2.2.2
  have hz := Rat.le_of_lt hi.positive
  have hh : uPower 89 ≤ μ := hp_anti (by decide +kernel : 64 ≤ 2200*89)
  have hf := eta_unit hj
  rw [←up_one] at hf
  rw [show uPower 90=uPower 1*uPower 89 from up_add 1 89,Rat.mul_assoc]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hf (Rat.mul_nonneg (up_nn _) hz))
    (Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right hh hz) (Rat.le_of_lt (eta_pos j)))

include ht hn
theorem exception_cost (hj : j ∈ levels) (hw : H.massCost=W)
    (hb : H.Dstar d ≤ gammaCF^90*H.massCost) (hf : H.TrailBound d)
    (hc : H.Compared d C F (H.diffuseTrial d M L a N j)) :
    rs (H.exceptionGraph d M L a j S) (H.roadFee d) ≤ 500*μ*W := by
  have hz := t.exceptional_parents h hi ht hn hj hw hb hf hc
  rw [Rat.mul_assoc] at hz
  rw [exceptionGraph,rs_map,Rat.mul_assoc]
  have hh : rs (H.exceptionBuys d M L a j S) (fun e => H.roadFee d (graphEnd (ends M) e)) ≤
      rs (H.exceptionBuys d M L a j S) (Link.ticket H d) := by
    apply rs_mono
    intro e he
    obtain ⟨_,hr,hx⟩ := t.exception_link h hi he
    exact t.link_road hf hr hx
  have hy := Rat.le_trans (t.tip_excess h hi j)
    (Rat.mul_le_mul_of_nonneg_left (t.buy_room h hi hj) (by decide +kernel))
  rw [Rat.mul_comm (4:Rat),Rat.mul_assoc] at hy
  exact (show ∀ x y p u : Rat, x ≤ y → p ≤ 210*u → y-2*p ≤ u*4 → 0 ≤ u →
    x ≤ 500*u by intros;grind) _ _ _ _ hh hz (Rat.le_of_mul_le_mul_left hy (eta_pos j))
    (Rat.mul_nonneg (Rat.le_of_lt mu_spec.1) (Rat.le_of_lt hi.positive))
#print axioms exception_cost

end Sampled
end ConstrainedForest.Instance.TrailSystem
