import VisibleThreshold
/-! A single pair of terminal witnesses separates every visible edge. The mixed cut of any two such edges has zero demand. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

open Trades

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
include t h hi ht

omit t h hi ht in
theorem mix_toward (H : I.TrailSystem) (U V : I.Cut) (x : I.Vertex) :
    H.need (mixCut U V)=H.need (mixCut (toward H.P U x) (toward H.P V x)) := by
  apply H.need_local.agree
  intro a ha b hb
  simp only [mixCut,toward,wing,mem_verts.mp ha,mem_verts.mp hb,Bool.true_and]
  exact (show ∀ u v w z i k : Bool, ((u != v)≠(w != z)) ↔
    (((u == i) != (v == k))≠((w == i) != (z == k))) by decide +kernel) _ _ _ _ _ _

omit ht in
theorem root_witnesses (j : Nat) :
    ∃ x ∈ verts H.P, ∃ z ∈ verts H.P, ∀ q ∈ H.visible d M L a j S,
      straddles (H.splitLabel d M L a S q) (x,z)=true := by
  by_cases he : ∃ q, q ∈ H.visible d M L a j S
  · exact ((t.visible_bright j).line t h).common_path t h hi he
  have hu : verts H.P≠[] := by have := t.tree.size; intro hh; rw [hh] at this;contradiction
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hu
  exact ⟨x,hx,x,hx,fun _ h => False.elim (he ⟨_,h⟩)⟩

theorem visible_mix (hq : q ∈ H.visible d M L a j S) (hr : r ∈ H.visible d M L a j S)
    (hx : x ∈ verts H.P) (hz : z ∈ verts H.P)
    (he : straddles (H.splitLabel d M L a S q) (x,z)=true)
    (hf : straddles (H.splitLabel d M L a S r) (x,z)=true) :
    H.need (mixCut (H.splitLabel d M L a S q) (H.splitLabel d M L a S r))=false := by
  have g := t.visible_bright j
  obtain ⟨hu,hu',_⟩ := g.valid _ hq
  obtain ⟨hv,hv',_⟩ := g.valid _ hr
  have hq' : toward H.P (H.splitLabel d M L a S q) x ∈ H.allWings d M L a S H.P
      (H.visible d M L a j S) := flank_iff.mpr ⟨q,hq,(H.splitLabel d M L a S q x),rfl⟩
  have hr' : toward H.P (H.splitLabel d M L a S r) x ∈ H.allWings d M L a S H.P
      (H.visible d M L a j S) := flank_iff.mpr ⟨r,hr,(H.splitLabel d M L a S r x),rfl⟩
  rw [mix_toward H _ _ x]
  rcases t.along_path g.block hu hu' hv hv' (mem_verts.mp hx) (mem_verts.mp hz) he hf with hs|hs
  · rw [mix_nested hs]
    exact need_zero (sub_trans (diff_sub_left _ _) (wing_sub _ _ _)) (g.between t h hi ht hq' hr' hs)
  rw [mix_comm,mix_nested hs]
  exact need_zero (sub_trans (diff_sub_left _ _) (wing_sub _ _ _)) (g.between t h hi ht hr' hq' hs)

end Sampled
end ConstrainedForest.Instance.TrailSystem
