import Uninvolved
/-! Each of the two distinct blocks requires one tracked cut, regardless of the numbering of the colors. -/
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

variable {J : List (Key I)} {Φ₀ : Key I → Trail I → Rat} {Φ : Key I → Pin I → Color 2}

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

omit hi in
theorem first_paint (g : H.Bright d M L a j S A Q) (hu : U ∈ H.allWings d M L a S A Q)
    (hd : disj A V) (hx : H.Marking d M (duo U V)) :
    H.blockPaint d M L a (duo U V) A ≤ 2*betaAt j := by
  obtain ⟨q,hq,b,rfl⟩ := flank_iff.mp hu
  obtain ⟨hr,hs,hb,_⟩ := g.valid _ hq
  have hw : H.Drawn d M L a S (duo (wing A (H.splitLabel d M L a S q) b) V) A [q] := by
    refine ⟨by simp [hr,hs],?_⟩
    intro i x y hx hy he
    have hi : i=0 ∨ i=1 := by omega
    rcases hi with rfl|rfl
    · exact ⟨q,List.mem_cons_self,fun hh => he (by simp [wing,hx,hy,hh])⟩
    · exact False.elim (he ((hd _ hx).trans (hd _ hy).symm))
  exact Bright.singleton_draw t h hw hx hb

omit t h hi in
theorem narrow_disj (hd : disj A B) (hv : sub V B) : disj A V :=
  fun _ hx => Bool.eq_false_iff.mpr (fun hh => Bool.noConfusion ((hd _ hx).symm.trans (hv _ hh)))

theorem wing_charges (hj : j ∈ levels) (ho : o ∈ H.inbox d M L a j S r)
    (hd : o' ∈ H.inbox d M L a j S r) (hn : o≠o')
    (hu : U ∈ H.allWings d M L a S o.child (H.stops d M L a j S o))
    (hv : V ∈ H.allWings d M L a S o'.child (H.stops d M L a j S o')) :
    H.Marking d M (duo U V) ∧ I.f U=true ∧ I.f V=true ∧
      H.bar d M U≤2+2*betaAt j+3*uPower 90 ∧ H.bar d M V≤2+2*betaAt j+3*uPower 90 ∧
      H.restPaint d M L a r (duo U V)≤4*betaAt j := by
  have g := post_bright (retained_post (in_kept ho))
  have g' := post_bright (retained_post (in_kept hd))
  have ha := Bright.inside hu
  have hb := Bright.inside hv
  have hm := t.inbox_apart h hi hj ho hd hn
  have he := narrow_disj hm hb
  have hf := narrow_disj (disj_symm hm) ha
  have hx := duo_mark (d:=d) (narrow_disj (disj_symm hf) hb) (g.small t h hi hu) (g'.small t h hi hv)
  refine ⟨hx,g.lit_side hu,g'.lit_side hv,g.degree t h hi hu,g'.degree t h hi hv,?_⟩
  exact Rat.le_trans (t.rest_sub h hi hj ho hd hn ha hb) (Rat.le_trans
    (price_add (t.first_paint h g hu he hx) (g'.one_paint t h hv hf hx))
    ((show ∀ b : Rat, 2*b+2*b≤4*b by intros;grind) _))

end Sampled
end ConstrainedForest.Instance.TrailSystem
