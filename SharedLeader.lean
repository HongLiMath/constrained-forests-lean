import CutRemnant
/-! If the same strong source reached a nested block, its own mass would force every stopped cut inside it. -/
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
theorem side_not_small (hj : j ∈ levels) (hr : H.Supporter d M L a j S o r)
    (hq : q ∈ H.stops d M L a j S o) (h : H.Arena d M s)
    (hs : sub (wing o.child (H.splitLabel d M L a S q) b) U) (hu : sub U o.child)
    (he : H.sourceCut d M r U ≤ 2*tauAt j+2*uPower 90) : False :=
  (show ∀ e a c z u t : Rat, e ≤ 2*a → a ≤ c → c ≤ 2*t+2*u →
    10*(z+t+10*u)<e → 0 ≤ u → 0 < z → 0 < t → False by intros;grind)
    _ _ _ _ _ _ (hr.serves _ hq b) (hr.above.inclusion h hs hu) he
      (TrailSystem.trace_room hj) (up_nn _) (beta_pos j) (tau_pos j)

theorem forced_inner (hj : j ∈ levels) (ho : o ∈ H.posts d M L a j S)
    (hd : o' ∈ H.posts d M L a j S) (hp : H.Partners d M L a j o r v)
    (hs : sub o'.child o.child) (hc : 1-tauAt j ≤ H.sourceCut d M r o'.child)
    (hq : q ∈ H.stops d M L a j S o) : sub q.top o'.child := by
  have hr := t.pair_support h hi hj ho hp
  have hh := hr.above.deduction (H:=H) (d:=d) (M:=M) hs
  have he := (show ∀ x y z t u : Rat, x+y=z → z ≤ 1+t+u → 1-t ≤ x → 0 ≤ u →
    y ≤ 2*t+2*u by intros;grind) _ _ _ _ _ hh (t.supporter_cap h hi hj ho hp) hc (up_nn _)
  apply Classical.byContradiction
  intro hn
  have hg := t.away_constant (stops_iff.mp hq).1 (post_bright hd).block hn
  obtain ⟨x,hx⟩ := ((post_bright hd).line t h).end_live t h hi (post_iff.mp hd).2 true
  have hu := t.tip_sub h hi hd true x hx
  apply side_not_small (b:=!(H.splitLabel d M L a S q x)) hj hr hq h _ (diff_sub_left _ _) he
  intro z hz
  obtain ⟨hz,hf⟩ := wing_iff.mp hz
  have h0 : o'.child z=false := Bool.eq_false_iff.mpr fun ht => by
    have hv := hg z (mem_verts.mpr ht) x (mem_verts.mpr hu)
    grind
  simp [diff,hz,h0]

theorem remnant_degree (ho : o ∈ H.posts d M L a j S) (hd : o' ∈ H.posts d M L a j S)
    (hs : sub o'.child o.child) (hc : 1-tauAt j ≤ H.arrival d M o.child o'.child) :
    H.bar d M (diff o.child o'.child) ≤ 3 :=
  (show ∀ x y z a b u : Rat, x+2*a=y+z → y ≤ 2+u → z ≤ 2+u → 1-b ≤ a →
    10000*b ≤ 1 → 1000000000*u ≤ 1 → x ≤ 3 by intros;grind) _ _ _ _ _ _
    (diff_degree hs) (t.post_bar h hi ho) (t.post_bar h hi hd) hc
      (tau_tiny j) (up_tiny (by decide))

end Sampled
end ConstrainedForest.Instance.TrailSystem
