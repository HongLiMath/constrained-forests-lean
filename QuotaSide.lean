import PortCapacity
/-! Orient an arbitrary test away from a constant child. Only one-end marginals are needed after changing the pairing. -/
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

theorem upstream_disjoint (hr : r ∈ H.ordList L a) (ha : A ∈ r.kids)
    (hd : disj A X) : Upstream r X := by
  rintro (_|x) (_|z) he hx hz <;> try contradiction
  have hn : A x ≠ A z := binary_port (t.ord_legal hr) (t.ord_len hr) ha he
  exact hn ((disj_symm hd _ hx).trans (disj_symm hd _ hz).symm)

theorem quota_side (hr : r ∈ H.ordList L a) (hs : QuietChild r X) :
    ∃ U, rs (verts U) (H.portQuota d M r)=H.sourceCut d M r X ∧
      ∀ i, straddles X i=true → U i.1=true ∨ U i.2=true := by
  obtain ⟨A,ha,hh⟩ := hs
  by_cases he : ∃ x, A x=true ∧ X x=true
  · obtain ⟨x,hx,hx'⟩ := he
    have hd : disj A (compl X) := by
      intro z hz
      rw [compl,hh z (mem_verts.mpr hz) x (mem_verts.mpr hx),hx'];rfl
    refine ⟨compl X,(t.portQuota_total hr (t.upstream_disjoint hr ha hd)).trans
      (t.portQuota_flip hr X),?_⟩
    intro i hi
    cases h1 : X i.1 <;> cases h2 : X i.2 <;> simp [straddles,compl,h1,h2] at hi ⊢
  have hd : disj A X := fun z hz => Bool.eq_false_iff.mpr (fun h => he ⟨z,hz,h⟩)
  refine ⟨X,t.portQuota_total hr (t.upstream_disjoint hr ha hd),?_⟩
  intro i hi
  cases h1 : X i.1 <;> cases h2 : X i.2 <;> simp [straddles,h1,h2] at hi ⊢

end Sampled
end ConstrainedForest.Instance.TrailSystem
