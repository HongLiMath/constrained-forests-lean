import EscapeNumbers
/-! Split retained blocks according to visibility of their two serving edges. The final average is strict. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

def nearTop := H.rootFlag d M L a j S o.parent ||
  H.rootFlag d M L a j S (H.lead d M L a j o)
def nearPosts := (H.keptPosts d M L a j S).filter (H.nearTop d M L a j S)
def farPosts := (H.keptPosts d M L a j S).filter fun w => !H.nearTop d M L a j S w

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

theorem near_iff : o ∈ H.nearPosts d M L a j S ↔
    o ∈ H.keptPosts d M L a j S ∧ H.nearTop d M L a j S o=true := List.mem_filter

theorem far_iff : o ∈ H.farPosts d M L a j S ↔
    o ∈ H.keptPosts d M L a j S ∧ H.nearTop d M L a j S o=false := by
  simp [farPosts]

theorem posts_split (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (L : Book I.n)
    (a : I.Cut → Bool) (j : Nat) (S : Choice I) :
    rs (H.keptPosts d M L a j S) (H.stopPrice d M L a j S) =
      rs (H.nearPosts d M L a j S) (H.stopPrice d M L a j S) +
      rs (H.farPosts d M L a j S) (H.stopPrice d M L a j S) := by
  rw [nearPosts,farPosts,rs_filter,rs_filter,←rs_add]
  apply rs_congr
  intro o _
  cases H.nearTop d M L a j S o <;> simp

theorem escape_index {B R D Y X : Nat → Rat} {z w p : Rat} (hw : 0 < w)
    (hz : gap z w ≤ 62*μ*w)
    (hb : rs levels B ≤ 13*z + 64*(uPower 20*w))
    (hd : rs levels D ≤ 64*((1/1000)*z)) (hp : p ≤ uPower 35*w)
    (he : ∀ j ∈ levels, X j ≤ B j+R j+D j+Y j+((51/100)*X j+2*(uPower 20*w))+p)
    (hr : ∀ j ∈ levels, R j ≤ (6/10000)*w+(1/128)*z)
    (hy : ∀ j ∈ levels, Y j ≤ (1/1000000)*w) :
    ∃ j ∈ levels, X j < (44/100)*w := by
  have hi := rs_mono he
  have hc := rs_mono hr
  have hf := rs_mono hy
  rw [rs_add,rs_add,rs_add,rs_add,rs_add,rs_add,rs_smul,Sampled.level_const,Sampled.level_const] at hi
  rw [Sampled.level_const] at hc hf
  have ht := escape_numbers hw hz hb hd (x:=rs levels X)
    (Rat.le_trans hi (price_add (price_add (price_add (price_add (price_add
      Rat.le_refl hc) Rat.le_refl) hf) Rat.le_refl) Rat.le_refl)) hp rfl
  apply Classical.byContradiction
  intro hn
  apply Rat.not_le.mpr ht
  rw [←Sampled.level_const]
  exact rs_mono fun _ hj => Rat.not_lt.mp fun ha => hn ⟨_,hj,ha⟩
end ConstrainedForest.Instance.TrailSystem
