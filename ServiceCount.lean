import TwoRequests
/-! Count all incidences between retained blocks and their two servers, including both requests of one block. -/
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

omit h hi in
theorem mail_sum (he : InSet (H.keptPosts d M L a j S) E) (p : Branch I.n → Rise I.n → Rat) :
    rs (H.ordList L a) (fun r => rs (H.mail d M L a j E r) (p r)) =
      rs E (fun o => rs (H.servers d M L a j o) (fun r => p r o)) := by
  simp only [mail,rs_filter]
  rw [rs_swap]
  apply rs_congr
  intro o ho
  rw [←rs_filter (H.ordList L a) (fun r => decide (r ∈ H.servers d M L a j o))
    (fun r => p r o)]
  have hs := servers_sub (he o ho)
  apply same_sum (t.ord_distinct.filter _) hs.unique
  intro r
  simp only [List.mem_filter,decide_eq_true_iff]
  exact ⟨And.right,fun hh => ⟨hs.incl _ hh,hh⟩⟩

theorem service_cost (hj : j ∈ levels) (he : Subfamily (H.keptPosts d M L a j S) E)
    {p : Branch I.n → Rat} (hn : Nonnegative (H.ordList L a) p) :
    rs E (fun o => rs (H.servers d M L a j o) p) ≤ 2*rs (H.ordList L a) p := by
  rw [←t.mail_sum he.incl (fun r _ => p r),←rs_smul]
  apply rs_mono
  intro r hr
  rw [rs_const]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (t.mail_length h hi hj he r))
    (hn r hr)

omit h hi in
theorem twice_requested (he : InSet (H.keptPosts d M L a j S) E) (p : Rise I.n → Rat) :
    rs (H.ordList L a) (fun r => rs (H.mail d M L a j E r) p) = 2*rs E p := by
  rw [t.mail_sum he (fun _ o => p o),←rs_smul]
  apply rs_congr
  intro o _
  rw [servers,rs_cons,rs_cons,rs_nil,Rat.add_zero]
  grind
#print axioms service_cost

end Sampled
end ConstrainedForest.Instance.TrailSystem
