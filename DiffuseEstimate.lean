import DiffuseSuccess
/-! Deterministically fixing the auxiliary tree bounds the total parent price of the entire predetermined diffuse family. -/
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
include t h hi hn

theorem diffuse_choice (j : Nat) :
    let D := H.diffuseDraw d M L a N j
    2*H.sampleBill d L a D - rs (H.diffuseOK d M L a j D) parentPrice ≤
    2*rs (H.sourceBook L a) (fun r => (H.sourceLaw d M L a N r).mean
      (fun xs => rs xs (Link.ticket H d))) -
    rs (H.diffuseList d M L a j) (fun o => miss (H.sourceBook L a)
        (interferes o) (H.sourceLaw d M L a N)*parentPrice o) :=
  choose_avoid t.joined.unique (fun _ hr => t.slot_valid h hi hn hr) (H.diffuseList d M L a j)
    (fun xs => rs xs (Link.ticket H d)) parentPrice interferes []

theorem diffuse_bound (hj : j ∈ levels) (hf : H.TrailBound d)
    (hc : H.Compared d C F (H.diffuseTrial d M L a N j)) :
    rs (H.diffuseList d M L a j) parentPrice ≤ uPower 80*W := by
  have hd := t.diffuse_sample h hi hn j
  have hr := hd.diffuse_saved h.placed.nonneg hf hc j
  unfold baseGap at hr
  have he := (show ∀ x y z a b c f g k : Rat, x ≤ y → 2*z-a ≤ 2*b-y →
    a ≤ 2*(c+z-f) → c+b-f ≤ g → 0 ≤ g → 1000000000*g ≤ k → x ≤ k by intros;grind)
    _ _ _ _ _ _ _ _ _ (t.diffuse_gain h hi hn hj) (t.diffuse_choice h hi hn j) hr
    (t.prepared.source_mean h hi hn) (Rat.mul_nonneg (up_nn _) (Rat.le_of_lt hi.positive))
    (separated_scales (by decide : 84 < 85) (Rat.le_of_lt hi.positive))
  apply Rat.le_of_mul_le_mul_left _ (up_pos 4)
  rw [←Rat.mul_assoc,←up_add]
  exact he
#print axioms diffuse_bound

end Sampled
end ConstrainedForest.Instance.TrailSystem
