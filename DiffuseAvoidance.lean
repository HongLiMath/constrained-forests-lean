import DiffuseBounds
/-! A uniform lower bound on the probability of getting no secondary contact. -/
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

theorem diffuse_avoidance (hj : j ∈ levels) (ho : o ∈ H.diffuseList d M L a j) :
    uPower 4 ≤ miss (H.sourceBook L a) (interferes o) (H.sourceLaw d M L a N) := by
  have hp := up_pos 1
  have hs := up_small (by decide : 0 < 1)
  have hg := up_gap (by decide : 1 < 4)
  rw [up_one] at hp hs hg
  exact (show ∀ u x y : Rat, 1000000000*u ≤ x → 0 ≤ u → x ≤ 5*y → u ≤ y by intros;grind)
    _ _ _ hg (up_nn _) (dispersed (fun _ hr => t.slot_valid h hi hn hr) (fun _ hr => t.diffuse_cap h hi hn hj ho hr)
      (Rat.le_of_lt hp) (Rat.le_of_lt hs) (t.diffuse_sum h hi hn ho))

theorem diffuse_gain (hj : j ∈ levels) :
    uPower 4*rs (H.diffuseList d M L a j) parentPrice ≤
      rs (H.diffuseList d M L a j) (fun o => miss (H.sourceBook L a)
        (interferes o) (H.sourceLaw d M L a N)*parentPrice o) := by
  rw [←rs_smul]
  exact rs_mono fun _ ho => Rat.mul_le_mul_of_nonneg_right (t.diffuse_avoidance h hi hn hj ho)
    (Rat.le_of_lt (t.ord_pos (diffuse_parent ho)))

theorem diffuse_sample (j : Nat) :
    H.Sampled d M L a W (H.diffuseDraw d M L a N j) := by
  have hv := ((H.diffusePlan d M L a j).choose_spec (m:=H.sourceLaw d M L a N)
    t.joined.unique (fun _ hr => t.slot_valid h hi hn hr) []).1
  apply t.prepared.sampled h hi hn
  intro r hr
  obtain ⟨i,hm,he⟩ := hv r hr
  exact ⟨i,hm,he.symm⟩
#print axioms diffuse_avoidance

end Sampled
end ConstrainedForest.Instance.TrailSystem
