import ExceptionEstimate
/-! Every light cut within a nonempty block receives more than beta from its parent on both sides. -/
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

theorem separated_port_floor (hj : j ∈ levels) (ho : o ∈ H.posts d M L a j S)
    (hr : r ∈ H.stops d M L a j S o)
    (hu : sub U o.child) (hl : 1-betaAt j-uPower 90 ≤ H.arrival d M o.child U)
    (hd : disj U (wing o.child (H.splitLabel d M L a S r) c)) :
    betaAt j < H.sourceCut d M o.parent U := by
  have hp := post_ord ho
  have ha := post_kid ho
  have he := t.disjoint_ports h hp ha hu (wing_sub _ _ _) hd
  have ht := ((post_bright ho).line t h).light _ hr
  have h1 := (t.wings h hi ht.1 (post_bright ho).block ht.2.1 c ht.2.2).1
  have h2 := port_partition (H:=H) (d:=d) (M:=M) (t.ord_legal hp)
    (t.ord_len hp) ha (H.splitLabel d M L a S r) c
  exact (show ∀ u v m a x y z b t e w : Rat, u+v+m ≤ a+x+y → 1-b-w ≤ u → 1-b-w ≤ v →
    a ≤ 2+w → y+z=m → e ≤ z → 10*(b+t+10*w)<e → 0 < b → 0 < t → 0 ≤ w → b < x by
    intros;grind) _ _ _ _ _ _ _ _ _ _ _ he hl h1 (t.post_bar h hi ho) h2 (parent_serves hr (!c))
      (TrailSystem.trace_room hj) (beta_pos j) (tau_pos j) (up_nn _)

theorem post_port_floor (hj : j ∈ levels) (ho : o ∈ H.posts d M L a j S)
    (hq : q ∈ H.ordList L a) (hs : sub q.top o.child)
    (he : H.augTrace d M L a S q o.child < betaAt j) (b : Bool) :
    betaAt j < H.sourceCut d M o.parent (wing o.child (H.splitLabel d M L a S q) b) := by
  obtain ⟨r,hr⟩ := (post_iff.mp ho).2
  obtain ⟨hv,ht,_⟩ := stops_iff.mp hr
  have ha := (post_bright ho).block
  let U := wing o.child (H.splitLabel d M L a S q) b
  let X := H.splitLabel d M L a S r
  have hl := (t.wings h hi hq ha hs b (Rat.le_trans (t.trace_le h _ _) (Rat.le_of_lt he))).1
  have hg (c) (hu : sub (wing o.child X c) U) : betaAt j < H.sourceCut d M o.parent U := by
    have hz : betaAt j < etaAt j :=
      (show ∀ x : Rat, 0 < x → x < 4096*x by intros;grind) _ (beta_pos j)
    exact lt_le hz (Rat.le_trans (parent_serves hr c)
      ((upstream_child (post_kid ho)).inclusion h hu (wing_sub _ _ _)))
  rcases t.compatible ha hq hs hv ht b true with h1|h1|h1|h1
  · exact t.separated_port_floor h hi hj ho hr (wing_sub _ _ _) hl
      (c:=false) (fun x hx => wing_disj _ _ true x (h1 _ hx))
  · exact hg true h1
  · exact t.separated_port_floor h hi hj ho hr (wing_sub _ _ _) hl h1
  · apply hg false
    intro x hx
    have ht' := (wing_iff.mp hx).1
    rw [←h1,cup,Bool.or_eq_true] at ht'
    exact ht'.resolve_right fun hh => Bool.noConfusion
      ((wing_iff.mp hx).2.symm.trans (wing_iff.mp hh).2)

end Sampled
end ConstrainedForest.Instance.TrailSystem
