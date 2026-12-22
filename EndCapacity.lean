import RootBound
/-! A serving group misses the two designated tips with mass bounded by seven times the scale. -/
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

def tipPair := cup (H.tip d M L a j S o true) (H.tip d M L a j S o false)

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

theorem tips_total (hj : j ∈ levels) (ho : o ∈ H.keptPosts d M L a j S)
    (hp : H.Partners d M L a j o r v) :
    1-7*betaAt j ≤ H.sourceCut d M r (H.tipPair d M L a j S o) := by
  have hm := retained_post ho
  have u := t.pair_support h hi hj hm hp
  have w := t.pair_support h hi hj hm (partner_swap hp)
  have hs := sub_cup (t.tip_sub h hi hm true) (t.tip_sub h hi hm false)
  have he : H.center d M L a j S o=diff o.child (H.tipPair d M L a j S o) := by
    obtain ⟨q,hq⟩ := (post_iff.mp hm).2
    have hn : (H.stops d M L a j S o).isEmpty=false := by
      cases hx : H.stops d M L a j S o with
      | nil => rw [hx] at hq; cases hq
      | cons => rfl
    rw [center,midLane,hn]
    rfl
  have hx := u.above.split (H:=H) (d:=d) (M:=M) hs
    (diff_sub_left _ _) (disj_symm (diff_disjoint _ _))
  rw [diff_union hs] at hx
  have hz := t.outside_two h u.source w.source (partner_apart hp) u.above w.above
    (show sub (H.center d M L a j S o) o.child by rw [he];exact diff_sub_left _ _)
  have hb := t.center_light h hi hm
  have hw := h.source_nonneg v (H.center d M L a j S o)
  rw [he] at hz hb hw
  exact (show ∀ a b x y z k : Rat, 1000000000*k≤b → 0<b → 1-4*b≤a → a=x+y →
    y+z≤2*b+3*k → 0≤z → 1-7*b≤x by intros;grind)
    _ _ _ _ _ _ (sub_unit hj) (beta_pos j) u.large hx (Rat.le_trans hz hb) hw

theorem tip_big (hj : j ∈ levels) (ho : o ∈ H.keptPosts d M L a j S)
    (hp : H.Partners d M L a j o r v) (b : Bool) :
    etaAt j ≤ 2*H.sourceCut d M r (H.tip d M L a j S o b) := by
  obtain ⟨q,hq,c,hc⟩ := flank_iff.mp (t.tip_wing h hi (retained_post ho) b)
  rw [hc]
  exact (t.pair_support h hi hj (retained_post ho) hp).serves _ hq c

end Sampled
end ConstrainedForest.Instance.TrailSystem
