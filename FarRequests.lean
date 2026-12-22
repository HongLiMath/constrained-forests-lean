import JointCells
/-! Ordinary groups outside the visible tree receive the requests of their far blocks. -/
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

variable {σ σ' : Rise I.n → Bool} {U₀ V₀ : Bool → I.Cut}

variable {A₁ : Trades I (Branch I.n)} {op : Law (Move I)} {δ : Bool} {o₁ o₂ : Rise I.n}

def inbox (r : Branch I.n) := H.mail d M L a j (H.farPosts d M L a j S) r
def principals := (H.ordList L a).filter fun r => (H.inbox d M L a j S r).any (fun _ => true)
def team (r : Branch I.n) := r :: (H.inbox d M L a j S r).map (fun o => H.mate d M L a j o r)
def tasks (r : Branch I.n) := (H.inbox d M L a j S r).flatMap (H.stops d M L a j S)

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
include t

omit t in
theorem inbox_iff : o ∈ H.inbox d M L a j S r ↔
    o ∈ H.farPosts d M L a j S ∧ r ∈ H.servers d M L a j o := mail_iff

omit t in
theorem in_kept (ho : o ∈ H.inbox d M L a j S r) : o ∈ H.keptPosts d M L a j S :=
  (far_iff.mp (inbox_iff.mp ho).1).1

omit t in
theorem in_partner (ho : o ∈ H.inbox d M L a j S r) :
    H.Partners d M L a j o r (H.mate d M L a j o r) :=
  (served (in_kept ho)).mp (inbox_iff.mp ho).2

omit t in
theorem in_ord (ho : o ∈ H.inbox d M L a j S r) : r ∈ H.ordList L a :=
  (serving_ord (in_kept ho) (in_partner ho)).1

omit t in
theorem in_little (ho : o ∈ H.inbox d M L a j S r) : H.lossMark d M L a r=false :=
  (serving_ord (in_kept ho) (in_partner ho)).2

omit t in
theorem in_far (ho : o ∈ H.inbox d M L a j S r) : H.rootFlag d M L a j S r=false := by
  have he := (far_iff.mp (inbox_iff.mp ho).1).2
  simp only [nearTop,Bool.or_eq_false_iff] at he
  rcases (in_partner ho).2 with ⟨rfl,_⟩ | ⟨_,rfl⟩
  · exact he.1
  exact he.2

omit t in
theorem principal_iff : r ∈ H.principals d M L a j S ↔ ∃ o, o ∈ H.inbox d M L a j S r := by
  rw [principals,List.mem_filter]
  simp only [List.any_eq_true,and_true]
  exact ⟨And.right,fun he => ⟨in_ord he.choose_spec,he⟩⟩

theorem far_family (j : Nat) : Subfamily (H.keptPosts d M L a j S) (H.farPosts d M L a j S) :=
  Subfamily.filtered (t.retained_simple j) _

theorem inbox_simple (r : Branch I.n) (j : Nat) : (H.inbox d M L a j S r).Nodup :=
  (t.far_family j).unique.filter _

include h hi in
theorem inbox_length (hj : j ∈ levels) (r : Branch I.n) : (H.inbox d M L a j S r).length ≤ 2 :=
  t.mail_length h hi hj (t.far_family j) r

end Sampled
end ConstrainedForest.Instance.TrailSystem
