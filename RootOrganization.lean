import RootOffer
/-! Lists of groups, claims and incidences for operations at visible root edges. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

open Paint
variable {colors₀ : Fin 2 → I.Cut} {r₁ r₂ w : Branch I.n} {y₀ y₁ : I.Vertex}

open Trades
variable {E E' : List (Rise I.n)} {m : Move I} {h₁ h₂ : Link I}

variable {π : Edge I.Vertex → Bool} {B₁ B₂ B₃ B₄ : Bid I} {m₁ m₂ : Law (Bid I)}

variable {A₀ : Trades I (Rise I.n)} {π' : Edge I.Vertex → Bool} (hf : H.TrailBound d)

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
include t h

omit t h in
theorem root_used (ho : o ∈ H.nearPosts d M L a j S) :
    Subfamily (H.ordList L a) ((H.rootMoves d M L a j S).used o) ∧
    ∀ w, w ∈ H.servers d M L a j o ↔ w ∈ (H.rootMoves d M L a j S).used o :=
  server_pair (near_iff.mp ho).1 (near_key ho).1

theorem root_organized (j : Nat) :
    Organization H L a (H.rootMoves d M L a j S) := by
  refine ⟨(t.near_family j).unique,fun _ ho => (root_used ho).1,?_,?_,?_⟩
  · intro o _
    exact ⟨stops_simple t,fun _ hq => (stops_iff.mp hq).1⟩
  · intro o ho q hq hh
    exact t.server_no_stop (near_iff.mp ho).1 hq (((root_used ho).2 _).mpr hh)
  intro o ho o' ho' q hq hq'
  have he := t.stop_once h (post_iff.mp (retained_post (near_iff.mp ho).1)).1
    (post_iff.mp (retained_post (near_iff.mp ho').1)).1 hq hq'
  subst o'
  exact clash_iff.mpr ⟨_,List.mem_cons_self,List.mem_cons_self⟩

include hi in
theorem root_uses (hj : j ∈ levels) (p : Branch I.n → Rat) (hn : Nonnegative (H.ordList L a) p) :
    rs (H.nearPosts d M L a j S) (fun o => rs ((H.rootMoves d M L a j S).used o) p) ≤
      4*rs (H.ordList L a) p := by
  have he := rs_congr (xs:=H.nearPosts d M L a j S)
    (f:=fun o => rs (H.servers d M L a j o) p)
    (g:=fun o => rs ((H.rootMoves d M L a j S).used o) p)
    (fun _ ho => same_sum (servers_sub (near_iff.mp ho).1).unique
      (root_used ho).1.unique (root_used ho).2 p)
  rw [←he]
  exact Rat.le_trans (t.service_cost h hi hj (t.near_family j) hn)
    (Rat.mul_le_mul_of_nonneg_right (by decide +kernel) (rs_nonneg hn))

end Sampled
end ConstrainedForest.Instance.TrailSystem
