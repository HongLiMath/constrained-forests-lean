import RegionalHits
/-! A regional witness supplies endpoints in one live source for the whole tested subfamily of a cycle class. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 
variable (E₀ : CircuitFinder)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

open Prepared
variable {G : Graph I.Vertex}
variable {w : Hop I.n} {y' x' z' : I.Vertex} {l' j' : Key I}
variable {E : Leg I.Vertex} {Z₀ : ConstrainedForest.Links I.n}

open Rect
variable {E₀} (ha : Asinowski) (he : Hierholzer E₀)
include ha he

theorem enough_capacity (hq : q ∈ H.ordList L a) (hn : R.length ≤ 16385)
    (hr : ∀ r ∈ R, r ∈ H.ordList L a ∧ H.cycleKey d M L a S (H.regionGraph d M L a j S E₀) q =
      H.cycleKey d M L a S (H.regionGraph d M L a j S E₀) r)
    (hb : betaAt j ≤ 128*loadOn (H.liveLinks d M L a j q S) (H.splitLabel d M L a S q)) :
    rs R (fun r => loadOn (H.liveLinks d M L a j q S)
      (mixCut (H.splitLabel d M L a S q) (H.splitLabel d M L a S r))) <
        loadOn (H.liveLinks d M L a j q S) (H.splitLabel d M L a S q) := by
  have hs := rs_mono (fun r hr' => t.region_difference h ha he hq (hr r hr').1 (hr r hr').2)
  rw [rs_const] at hs
  have hl : (R.length:Rat) ≤ 16385 := by exact_mod_cast hn
  have hu := Rat.mul_le_mul_of_nonneg_right hl (Rat.mul_nonneg (show (0:Rat) ≤ 2 by decide +kernel)
    (Rat.le_of_lt (limit_pos j true)))
  exact (show ∀ a b x y : Rat, 0 < b → 16777216*b=a → a ≤ 128*x →
    y ≤ 16385*(2*b) → y < x by intros;grind) _ _ _ _
    (limit_pos j true) (limit_scale j) hb (Rat.le_trans hs hu)

theorem common_region (hf : H.TrailBound d) (hq : q ∈ H.regionTargets d M L a j S)
    (hn : R.length ≤ 16385)
    (hr : ∀ r ∈ R, r ∈ H.ordList L a ∧ H.cycleKey d M L a S (H.regionGraph d M L a j S E₀) q =
      H.cycleKey d M L a S (H.regionGraph d M L a j S E₀) r) :
    ∃ v ∈ H.liveRegions d M L a j q S, ∃ x z, v.top x=true ∧ v.top z=true ∧
      ∀ r ∈ R, straddles (H.splitLabel d M L a S r) (x,z)=true := by
  rcases t.regional_witness h hf hq with ⟨v,hv,i,hi,hx,hy,hc⟩|hb
  · exact ⟨v,hv,i.1,i.2,hx,hy,fun r hh =>
      (code_iff.mp (hr _ hh).2 _ (local_paid _ hi)).symm.trans hc⟩
  obtain ⟨E,hE,_,hh⟩ := shared_leg (Y:=H.splitLabel d M L a S) (t.live_legal h q j)
    (t.enough_capacity h ha he (regional_iff.mp hq).1 hn hr hb)
  obtain ⟨v,hv,hE'⟩ := List.mem_flatMap.mp hE
  obtain ⟨hx,hy,_⟩ := t.vector_legal h (proper_region.mp (t.live_subset h hv)).1 true E hE'
  exact ⟨v,hv,E.x,E.y,hx,hy,hh⟩
#print axioms common_region

end Sampled
end ConstrainedForest.Instance.TrailSystem
