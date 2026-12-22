import ClientList
/-! Double counting valid for multiplicities. Each physical link pays at most once at each endpoint. -/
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

theorem client_charge (hj : j ∈ levels) (r : Branch I.n)
    {p : Rise I.n → Rat} {f : Link I → Rat} (hf : Nonnegative (H.localList d M r) f)
    (hp : Nonnegative (H.clients d M L a j S r) p)
    (hx : ∀ o ∈ H.clients d M L a j S r, ∀ e ∈ H.localList d M r, e.across o.child=true → p o ≤ f e) :
    (1-tauAt j)*rs (H.clients d M L a j S r) p ≤ 2*H.localSpend d M r f := by
  let R := H.clients d M L a j S r
  have h1 (o : Rise I.n) (ho : o ∈ R) :
      (1-tauAt j)*p o ≤ rs (H.localList d M r) fun e => ind (e.across o.child)*(e.rate H*f e) := by
    have hv := Rat.mul_le_mul_of_nonneg_right (t.client_supply h hi hj ho).large (hp _ ho)
    rw [sourceCut_sum,←rs_mul] at hv
    apply Rat.le_trans hv
    apply rs_mono
    intro e he
    cases hc : e.across o.child with
    | false =>
      simp only [show ind false=0 by rfl,Rat.mul_zero,Rat.zero_mul]
      exact Rat.le_refl
    | true =>
      rw [show ind true=1 by rfl,Rat.mul_one,Rat.one_mul]
      exact Rat.mul_le_mul_of_nonneg_left (hx _ ho _ he hc) (h.placed.local_rate_nn h.ready _ _ he)
  rw [←rs_smul,localSpend,←rs_smul]
  apply Rat.le_trans (rs_mono h1)
  rw [rs_swap]
  apply rs_mono
  intro e he
  rw [rs_mul]
  exact Rat.mul_le_mul_of_nonneg_right (t.client_link h hi hj r e)
    (Rat.mul_nonneg (h.placed.local_rate_nn h.ready _ _ he) (hf _ he))

theorem client_count (hj : j ∈ levels) (hr : r ∈ H.ordList L a) :
    (H.clients d M L a j S r).length ≤ 2 := by
  have hx := t.client_charge h hi hj r (p:=fun _ => 1) (f:=fun _ => 1)
    (fun _ _ => (by decide +kernel : (0:Rat) ≤ 1)) (fun _ _ => (by decide +kernel : (0:Rat) ≤ 1)) (fun _ _ _ _ _ => Rat.le_refl)
  simp only [rs_const,Rat.mul_one,localSpend,local_load] at hx
  apply Nat.le_of_not_lt
  intro he
  have hn : (3:Rat) ≤ ((H.clients d M L a j S r).length:Rat) := by exact_mod_cast he
  have hc := Rat.mul_le_mul_of_nonneg_left hn (Rat.le_of_lt (heavy_pos j))
  exact (show ∀ a b m u : Rat, (1-b)*3 ≤ a → a ≤ 2*m → m ≤ 1+u → 10000*b ≤ 1 →
    1000000000*u ≤ 1 → False by intros;grind) _ _ _ _ hc hx (t.rep_mass h hr).2 (tau_tiny j)
    (up_tiny (by decide))

end Sampled
end ConstrainedForest.Instance.TrailSystem
