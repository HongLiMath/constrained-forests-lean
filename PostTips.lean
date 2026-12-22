import Stops
/-! The two nonzero ends have substantial capacity from the parent. The middle attracts little exterior capacity. -/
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

omit t h hi in
theorem post_bright (ho : o ∈ H.posts d M L a j S) :
    H.Bright d M L a j S o.child (H.stops d M L a j S o) :=
  bright_stops (post_iff.mp ho).1 _

omit t h hi in
theorem post_kid (ho : o ∈ H.posts d M L a j S) : o.child ∈ o.parent.kids :=
  (rises_iff.mp (post_iff.mp ho).1).2

omit h hi in
theorem posts_simple (j : Nat) : (H.posts d M L a j S).Nodup :=
  t.joined.rises_simple.filter _

include ht in
theorem inactive_post (ho : o ∈ H.posts d M L a j S) : I.f o.child=false :=
  (post_bright ho).inactive t h hi ht (post_iff.mp ho).2

theorem post_bar (ho : o ∈ H.posts d M L a j S) : H.bar d M o.child ≤ 2+uPower 90 := by
  obtain ⟨q,hq⟩ := (post_iff.mp ho).2
  exact t.contains_bar h hi (stops_iff.mp hq).1 (post_bright ho).block (stops_iff.mp hq).2.1

theorem tip_wing (ho : o ∈ H.posts d M L a j S) (b : Bool) :
    H.tip d M L a j S o b ∈ H.allWings d M L a S o.child (H.stops d M L a j S o) :=
  ((post_bright ho).line t h).end_wing t h hi (post_iff.mp ho).2 b

theorem tip_sub (ho : o ∈ H.posts d M L a j S) (b : Bool) :
    sub (H.tip d M L a j S o b) o.child :=
  ((post_bright ho).line t h).end_sub t h hi (post_iff.mp ho).2 b

theorem tip_disjoint (ho : o ∈ H.posts d M L a j S) :
    disj (H.tip d M L a j S o true) (H.tip d M L a j S o false) :=
  ((post_bright ho).line t h).end_disj t h hi (post_iff.mp ho).2

theorem tip_port (ho : o ∈ H.posts d M L a j S) (b : Bool) :
    etaAt j ≤ H.sourceCut d M o.parent (H.tip d M L a j S o b) := by
  obtain ⟨q,hq,c,he⟩ := flank_iff.mp (t.tip_wing h hi ho b)
  rw [he]
  exact Rat.le_trans (redirect_iff.mp (stops_iff.mp hq).2.2.1).2.2 (smaller_port c)

theorem center_light (ho : o ∈ H.posts d M L a j S) :
    H.arrival d M o.child (H.center d M L a j S o) ≤ 2*betaAt j+3*uPower 90 :=
  ((post_bright ho).line t h).mid_charge t h hi (Rat.le_of_lt (beta_pos j))

theorem tip_split (ho : o ∈ H.posts d M L a j S) (hq : q ∈ H.stops d M L a j S o) :
    ∃ b, sub (H.tip d M L a j S o true) (wing o.child (H.splitLabel d M L a S q) b) ∧
      sub (H.tip d M L a j S o false) (wing o.child (H.splitLabel d M L a S q) (!b)) :=
  ((post_bright ho).line t h).separates t h hi hq

end Sampled
end ConstrainedForest.Instance.TrailSystem
