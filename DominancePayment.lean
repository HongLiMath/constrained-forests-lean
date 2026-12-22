import ClientCover
/-! The full dominance budget, as well as a general charge for marked ordinary sources. -/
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

variable {E : List (Rise I.n)}
theorem region_dominance (hj : j ∈ levels) (hd : E.Nodup)
    (hp : ∀ o ∈ E, ∃ r ∈ H.regionList L a, o ∈ H.clients d M L a j S r) :
    rs E parentPrice ≤ 200*μ*W := by
  have he := Rat.mul_le_mul_of_nonneg_left (t.cover_clients hd hp) (Rat.le_of_lt (heavy_pos j))
  have hh := rs_mono fun _ hr => t.regional_client h hi hj hr
  rw [rs_smul,rs_smul] at hh
  have hz := Rat.le_trans (t.prepared.region_j h) (t.prepared.two_prices h hi).1
  rw [Rat.mul_assoc] at hz ⊢
  have h1 : 0 ≤ rs E parentPrice := by
    apply rs_nonneg
    intro o ho
    obtain ⟨_,_,hv⟩ := hp o ho
    exact Rat.le_of_lt (t.ord_pos (post_ord (client_iff.mp hv).1))
  have ha := Rat.mul_le_mul_of_nonneg_right (tau_tiny j) h1
  rw [Rat.mul_assoc,Rat.one_mul] at ha
  have h2 := Rat.le_trans he hh
  rw [show ∀ x y : Rat, (1-x)*y=y-x*y by intros;grind] at h2
  exact (show ∀ x z p u : Rat, 10000*z ≤ x → x-z ≤ 2*p → p ≤ 62*u → 0 ≤ x →
    x ≤ 200*u by intros;grind) _ _ _ _ ha h2 hz h1

theorem ordinary_clients (hj : j ∈ levels) (hd : E.Nodup) (hr : InSet (H.ordList L a) R)
    (hp : ∀ o ∈ E, ∃ r ∈ R, o ∈ H.clients d M L a j S r) :
    rs E parentPrice ≤ 2*rs R Branch.p := by
  apply Rat.le_trans (t.cover_clients hd hp)
  rw [←rs_smul]
  apply rs_mono
  intro r hm
  have hv := hr _ hm
  have hx : ((H.clients d M L a j S r).length:Rat) ≤ 2 := by exact_mod_cast t.client_count h hi hj hv
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_right hx (Rat.le_of_lt (t.ord_pos hv)))
  rw [←rs_const]
  exact rs_mono fun _ ho => t.supporter_price (client_iff.mp ho).1 (t.client_supply h hi hj ho) hv
#print axioms region_dominance
#print axioms ordinary_clients

end Sampled
end ConstrainedForest.Instance.TrailSystem
