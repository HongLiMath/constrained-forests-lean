import NestedParent
/-! A split already present in the smaller block has only its excess trace available outside. -/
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
include t h

omit t in
theorem split_budget (hs : sub D A) (X : I.Cut) :
    H.internalCut d M D X+H.internalCut d M (diff A D) X ≤ H.internalCut d M A X := by
  rw [internalCut,internalCut,internalCut,←eval_add]
  apply rs_mono
  intro i hi
  apply Rat.mul_le_mul_of_nonneg_left _ ((h.placed.market_ok h.ready).nn i hi)
  dsimp only
  have h1 := up_sub hs i.x
  have h2 := up_sub hs i.y
  have h3 := lift_difference A D i.x
  have h4 := lift_difference A D i.y
  cases he : hitInside D X i.x i.y <;> cases hf : hitInside (diff A D) X i.x i.y <;>
    cases hg : hitInside A X i.x i.y <;> first | decide +kernel | skip
  all_goals
    simp only [hitInside,Strata.both] at he hf hg
    grind

omit t in
theorem two_wings_min (ha : sub A H.P) (X : I.Cut) (hc : ∀ b, Live (wing A X b)) :
    4 ≤ 2*H.internalCut d M A X + H.bar d M A := by
  have hh (b) := h.placed.bar_lower h.ready (sub_trans (wing_sub A X b) ha) (hc b)
  have h1 := hh true
  have h2 := hh false
  rw [wing_degree] at h1 h2
  exact (show ∀ a x y b : Rat, 2 ≤ a+x → 2 ≤ a+y → x+y=b → 4 ≤ 2*a+b by intros;grind)
    _ _ _ _ h1 h2 (H.arrives_split d M A X true)

theorem remnant_trace (hs : sub D A) (hq : q ∈ H.ordList L a) (hc : sub q.top D) :
    H.internalCut d M (diff A D) (H.splitLabel d M L a S q) ≤ H.augTrace d M L a S q A := by
  apply Rat.le_trans _ (t.trace_le h A q)
  exact (show ∀ a b c z : Rat, a+b ≤ c → 0 ≤ a-z → b ≤ c-z by intros;grind)
    _ _ _ _ (split_budget h hs (H.splitLabel d M L a S q)) (t.trace_nn h hq hc)

theorem remnant_flat (ho : o ∈ H.posts d M L a j S) (hs : sub D o.child)
    (hq : q ∈ H.stops d M L a j S o) (hc : sub q.top D)
    (hb : H.bar d M (diff o.child D) ≤ 3) :
    ∃ b, sub (wing o.child (H.splitLabel d M L a S q) b) D := by
  let X := H.splitLabel d M L a S q
  apply Classical.byContradiction
  intro hn
  have hv (b : Bool) : Live (wing (diff o.child D) X b) := by
    apply Classical.byContradiction
    intro he
    apply hn
    refine ⟨b,?_⟩
    intro x hx
    obtain ⟨ha,hf⟩ := wing_iff.mp hx
    cases hd : D x with
    | true => rfl
    | false =>
      exact False.elim (he ⟨x,wing_iff.mpr ⟨by simp [diff,ha,hd],hf⟩⟩)
  have ha := sub_trans (diff_sub_left o.child D) (t.joined.subset_block (post_bright ho).block)
  have hd := t.remnant_trace h hs (stops_iff.mp hq).1 hc
  have ht := (redirect_iff.mp (stops_iff.mp hq).2.2.1).2.1
  exact (show ∀ c b x z : Rat, 4 ≤ 2*c+b → b ≤ 3 → c ≤ x → x < z → 4*z ≤ 1 →
    False by intros;grind) _ _ _ _ (two_wings_min h ha X hv) hb hd ht (beta_small j)

end Sampled
end ConstrainedForest.Instance.TrailSystem
