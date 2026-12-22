import GatePassage
/-! The prescribed gate coloring pays one transition per changing endpoint pair, plus a quantified toll. -/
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

variable {A₁ : Trades I (Branch I.n)} {op : Law (Move I)} {δ : Bool} {o₁ o₂ : Rise I.n}

variable {θ : Branch I.n → Rise I.n → Bool} {Ω : Branch I.n → Law (Move I)}

variable {ν : Law (Move I)} {P₀ : Move I → Bool}

variable {π' : Edge I.Vertex → Bool}

open GreedyPort
variable {x₁ x₂ y₂ z₁ z₂ : I.Vertex} {A' B' : I.Cut}

variable {D₀ : Gates I} {g g' : Fork I} {L₀ : List (Fork I)}

variable {D₁ : Gates I} {k₀ k₁ : Key I} {p₀ : Trail I} {y₃ : I.Vertex}

open FourWay
variable {a₀ : I.Cut} {Z₀ : Fin 2 → I.Cut}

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

theorem type_transit (hr : r ∈ H.ordList L a) (m : H.FourReady d M j r D₀ A)
    (hc : TypeColors D₀ Z₀) (hk : k₀ ∈ H.atSource d L a r) (hp : p₀ ∈ H.G)
    (hg : H.green d k₀ p₀=true) (hl : label (I:=I) p₀=some k₁) :
    transit (H.typePaint d r D₀ A k₀) (hue Z₀) (H.parts d p₀) k₁.1 k₁.2 ≤
    ink (hue Z₀ k₁.1) (hue Z₀ k₁.2)+H.typeDebt d r D₀ A k₀ p₀ := by
  have hkey := (atSource_iff.mp hk).1
  have hloc := (atSource_iff.mp hk).2
  have hu := ((t.prepared.green_source h.placed.toPriced hkey hp hg).mpr hloc).1
  obtain ⟨htop,ha⟩ := ordinary_iff.mp hr
  have hf := (t.prepared.plan.active_fee htop ha (e:=Link.path p₀) (List.mem_filter.mp hu).2).1
  let b := A k₀.2
  let f := H.flipKey d k₀ b k₁
  have he : ink (hue Z₀ k₁.1) (hue Z₀ k₁.2) =
      ink (hue Z₀ (anchor k₁ f)) (hue Z₀ (anchor k₁ (!f))) := by
    cases f
    · rfl
    exact ink_comm _ _
  rw [he]
  obtain ⟨hx,hz,hw⟩ := h.placed.arrow_ends hkey hp hg hl b
  apply restore_ends (b:=b) hg hl
  apply transit_estimate _ _ hw (absent_nn D₀ (.path p₀))
  intro hlive hclean
  obtain ⟨hs,hd⟩ := t.fine_direction h hr hk m.child
  obtain ⟨⟨i,hi⟩,⟨l,hl'⟩⟩ := surviving m.toGatePosition hl (hs _ hx) (hd _ hz) hlive
  have hr' := t.ord_pos hr
  have hh := h.placed.read_left m.toHasPorts hkey hr' hx hi
  have ht' := h.placed.read_right m.toHasPorts hkey hr' (h.placed.far_terminal hp hkey hg hl hf b) hl'
  unfold transit
  rw [hc.left _ _ hi,hc.right _ _ hl']
  apply ideal_walk _ hw _ _ hclean hh ht'
  · exact m.toHasPorts.limited h.placed hkey hr' m.impossible b
      (physical_site (h.placed.contained _ (side_iff.mp hx).1))
  intro e he
  rw [arrows,if_pos hg] at he
  exact m.toHasPorts.limited h.placed hkey hr' m.impossible b (h.placed.oriented_physical hp he).2

end Sampled
end ConstrainedForest.Instance.TrailSystem
