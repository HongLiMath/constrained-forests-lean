import BrightWings
/-! The fundamental labeling of a binary group separates every link of that group. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

open Paint
variable {colors₀ : Fin 2 → I.Cut} {r₁ r₂ w : Branch I.n} {y₀ y₁ : I.Vertex}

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
include t

theorem owner_split (hv : v ∈ H.ordList L a) (ho : v.owns (some x) (some z)=true) :
    H.splitLabel d M L a S v x ≠ H.splitLabel d M L a S v z := by
  obtain ⟨U,hu,V,hv',hn,h1,h2⟩ := t.child_colors hv
  have hl := t.ord_legal hv
  have hh : U x ≠ U z := binary_port hl (t.ord_len hv) hu ho
  have hi : ∀ y, v.top y=true → U y=false → V y=true := by
    intro y hy h'
    obtain ⟨B,hb,hb'⟩ := hl.covers _ hy
    rcases two_exhaust (Nat.le_of_eq (t.ord_len hv)) hu hv' hn hb with rfl|rfl
    · rw [hb'] at h'; contradiction
    · exact hb'
  have ht : v.top x=true ∧ v.top z=true :=
    (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ho).1
  cases hx : U x <;> cases hz : U z
  · exact False.elim (hh (hx.trans hz.symm))
  · rw [h2 x (hi _ ht.1 hx),h1 z hz];decide
  · rw [h1 x hx,h2 z (hi _ ht.2 hz)];decide
  · exact False.elim (hh (hx.trans hz.symm))

theorem owner_wings (hv : v ∈ H.ordList L a) (ho : v.owns p l=true) (b : Bool) :
    up (wing H.P (H.splitLabel d M L a S v) b) p ≠
    up (wing H.P (H.splitLabel d M L a S v) b) l := by
  obtain ⟨x,z,U,V,rfl,rfl,hu,hw,_,hx,hz⟩ := (t.ord_legal hv).endpoints ho
  have hp := (t.joined.member _ (ordinary_iff.mp hv).1).1
  have h1 := hp _ ((t.ord_legal hv).below _ hu _ hx)
  have h2 := hp _ ((t.ord_legal hv).below _ hw _ hz)
  have he := t.owner_split hv ho
  simp only [up,wing,h1,h2,Bool.true_and]
  cases b <;> simp [he]

include h in
theorem owner_shared (hv : v ∈ H.ordList L a)
    (hu : U=wing H.P (H.splitLabel d M L a S v) b) (hd : disj U V) :
    H.sourceCut d M v V ≤ H.shared d M U V := by
  apply rs_mono
  intro e he
  apply Rat.mul_le_mul_of_nonneg_left _ ((h.placed.market_ok h.ready).nn _ he)
  apply ind_mono
  intro h'
  obtain ⟨ho,hh⟩ := (Bool.and_eq_true _ _).mp h'
  have h1 := up_disj hd e.x
  have h2 := up_disj hd e.y
  have h3 : up U e.x ≠ up U e.y := hu.symm ▸ t.owner_wings hv ho b
  simp only [joins,Bool.or_eq_true,Bool.and_eq_true]
  grind

end Sampled
end ConstrainedForest.Instance.TrailSystem
