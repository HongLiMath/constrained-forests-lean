import ShortGates
/-! The two requested wings induce the prescribed colors on every surviving port. -/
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
include t h hi

omit t h hi in
theorem duo_none (hx : U x=false) (hy : V x=false) : hue (duo U V) x=none := by
  apply List.find?_eq_none.mpr
  intro i _
  unfold duo
  split <;> simp [hx,hy]

omit t h hi in
theorem gate_colors (hm : disj A B) (hu : sub U A) (hv : sub V B)
    (ha : sub (D₀.left true) U) (hb : disj (D₀.left false) U) (hc : sub (D₀.left false) A)
    (hd : sub (D₀.right true) V) (he : disj (D₀.right false) V) (hf : sub (D₀.right false) B) :
    TypeColors D₀ (duo U V) := by
  have hh : disj U V := fun x hx => Bool.eq_false_iff.mpr fun hy =>
    Bool.noConfusion ((hm x (hu x hx)).symm.trans (hv x hy))
  constructor
  · intro b x hx
    cases b
    · apply duo_none (hb x hx)
      exact Bool.eq_false_iff.mpr fun hy =>
        Bool.noConfusion ((hm x (hc x hx)).symm.trans (hv x hy))
    exact (hue_iff (duo_apart hh) (i:=0)).mpr (ha x hx)
  intro b x hx
  cases b
  · refine duo_none ?_ (he x hx)
    exact Bool.eq_false_iff.mpr fun hy =>
      Bool.noConfusion ((hm x (hu x hy)).symm.trans (hf x hx))
  exact (hue_iff (duo_apart hh) (i:=1)).mpr (hd x hx)

theorem short_colors (hj : j ∈ levels) (he : H.inbox d M L a j S r=[o,o'])
    (hq : q ∈ H.stops d M L a j S o) (hv : v ∈ H.stops d M L a j S o') :
    let σ := H.endsAt d M L a j S r o o'
    TypeColors (H.remaining d M L a j S r o o')
      (duo (H.requestWing d M L a j S o q (σ o)) (H.requestWing d M L a j S o' v (σ o'))) := by
  intro σ
  obtain ⟨ho,hd⟩ := pair_members he
  have ha := retained_post (in_kept ho)
  have hb := retained_post (in_kept hd)
  have hu := t.end_orientation h hi ha hq (σ o)
  have hw := t.end_orientation h hi hb hv (σ o')
  apply gate_colors (t.inbox_apart h hi hj ho hd (t.pair_ne he))
    (Bright.inside (request_mem hq _)) (Bright.inside (request_mem hv _))
  · exact sub_trans spare_sub hu.1
  · exact fun x hx => hu.2 _ (spare_sub _ hx)
  · exact sub_trans spare_sub (t.tip_sub h hi ha _)
  · exact sub_trans spare_sub hw.1
  · exact fun x hx => hw.2 _ (spare_sub _ hx)
  exact sub_trans spare_sub (t.tip_sub h hi hb _)

end Sampled
end ConstrainedForest.Instance.TrailSystem
