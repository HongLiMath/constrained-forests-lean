import AvoidRoom
/-! Either wing at a redirect is avoided by all exterior sources with probability at least u. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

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

theorem redirect_arrival (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q)
    (hd : H.redirect d M L a j q S o=true) (b : Bool) :
    H.arrival d M o.child (wing o.child (H.splitLabel d M L a S q) b) ≤
    1+betaAt j+2*uPower 90 :=
  (t.wings h hi hq (Layout.child_block (List.mem_filter.mp ho).1)
    (ascent_iff.mp ho).2.2 b (Rat.le_trans (t.trace_le h _ _)
      (Rat.le_of_lt (redirect_iff.mp hd).2.1))).2.1

theorem redirect_single (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q)
    (hd : H.redirect d M L a j q S o=true) (b : Bool)
    (hr : r ∈ H.seniors L a o.child) :
    H.sourceCut d M r (wing o.child (H.splitLabel d M L a S q) b)+etaAt j ≤
    1+betaAt j+2*uPower 90 := by
  obtain ⟨hp,ha,_⟩ := ascent_iff.mp ho
  have ho' := ordinary_iff.mpr ⟨hp,(redirect_iff.mp hd).1⟩
  have hm (c : Bool) : etaAt j ≤ H.sourceCut d M o.parent
      (wing o.child (H.splitLabel d M L a S q) c) :=
    Rat.le_trans (redirect_iff.mp hd).2.2 (smaller_port c)
  by_cases he : r=o.parent
  · subst r
    refine Rat.le_trans (Rat.add_le_add_left.mpr (hm (!b))) ?_
    rw [port_partition (t.ord_legal ho') (t.ord_len ho') ha]
    exact (show ∀ x b u : Rat, x ≤ 1+u → 0 < b → 0 ≤ u → x ≤ 1+b+2*u by
      intros;grind) _ _ _ (t.rep_mass h ho').2 (beta_pos j) (up_nn _)
  have hw := t.upstream_of_external (Layout.child_block (List.mem_filter.mp ho).1)
    (senior_in _ hr) (superior_iff.mp (senior_iff.mp hr).2).2
  exact Rat.le_trans (Rat.add_le_add_left.mpr (hm b)) (Rat.le_trans
    (t.outside_two h (senior_in _ hr) hp he hw (upstream_child ha) (wing_sub _ _ _))
    (t.redirect_arrival h hi hq ho hd b))

include hn in
theorem wing_avoidance (hj : j ∈ levels) (hq : q ∈ H.ordList L a)
    (ho : o ∈ ascent (H.sourceBook L a) q) (hd : H.redirect d M L a j q S o=true) (b : Bool) :
    unitCF ≤ bypass (H.seniors L a o.child) (wing o.child (H.splitLabel d M L a S q) b)
      (H.sourceLaw d M L a N) := by
  let U := wing o.child (H.splitLabel d M L a S q) b
  refine bypass_min hj (dispersed (fun _ hr => t.slot_valid h hi hn (senior_in _ hr))
    (fun _ hr => Rat.le_trans (t.hit_cut h hi hn (senior_in _ hr) U)
      (avoid_single hj (t.redirect_single h hi hq ho hd b hr)))
    (five_nonneg j) (five_small j) ?_)
  have he := Rat.le_trans (t.senior_capacity h (Layout.child_block (List.mem_filter.mp ho).1)
    (wing_sub _ _ _)) (t.redirect_arrival h hi hq ho hd b)
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ?_ (by decide +kernel)) (avoid_total j he)
  rw [←rs_smul]
  exact rs_mono fun _ hr => t.hit_cut h hi hn (senior_in _ hr) U

end Sampled
end ConstrainedForest.Instance.TrailSystem
