import PairCells
/-! Two requests with zero cross unions use independently chosen links in the matched cells. -/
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

def tipCell (σ : Rise I.n → Bool) (o o' : Rise I.n) :=
  bothCuts (H.tip d M L a j S o (σ o)) (H.tip d M L a j S o' (σ o'))
def doubleRule (r : Branch I.n) (o o' : Rise I.n) :=
  let σ := H.endsAt d M L a j S r o o'
  (H.offerAt d M L a r (H.tipCell d M L a j S (fun o => !(σ o)) o o')).combine
    (H.offerAt d M L a r (H.tipCell d M L a j S σ o o')) (directPair r)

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
theorem two_reaches (he : H.inbox d M L a j S r=[o,o'])
    (σ : Rise I.n → Bool) (i : Edge I.Vertex)
    (hc : H.tipCell d M L a j S σ o o' i=true) : H.Reaches d M L a j S r σ i := by
  intro u hu
  simp only [he,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl
  · exact ((Bool.and_eq_true _ _).mp hc).1
  exact ((Bool.and_eq_true _ _).mp hc).2

omit t h hi ht in
theorem cross_all (he : H.inbox d M L a j S r=[o,o'])
    (hu : ∀ q ∈ H.stops d M L a j S o, ∀ v ∈ H.stops d M L a j S o',
        H.need (mixCut (H.requestWing d M L a j S o q (σ o))
          (H.requestWing d M L a j S o' v (σ o')))=false) : H.CrossZero d M L a j S r σ := by
  intro u h1 w h2 hn q hq v hv
  simp only [he,List.mem_cons,List.not_mem_nil,or_false] at h1 h2
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> subst u <;> subst w
  · exact False.elim (hn rfl)
  · exact hu _ hq _ hv
  · rw [mix_comm];exact hu _ hv _ hq
  exact False.elim (hn rfl)

theorem double_rule (hj : j ∈ levels) (hf : H.TrailBound d) (he : H.inbox d M L a j S r=[o,o'])
    (hz : H.CrossZero d M L a j S r (H.endsAt d M L a j S r o o')) :
    H.PartialRule d M L a j S r (H.endsAt d M L a j S r o o') [r] (H.doubleRule d M L a j S r o o') := by
  let σ := H.endsAt d M L a j S r o o'
  have hr := in_ord (pair_members he).1
  have hb : betaAt j ≤ 800*betaAt j :=
    (show ∀ x : Rat, 0<x → x≤800*x by intros;grind) _ (beta_pos _)
  obtain ⟨hs,hp⟩ := t.match_size h hi hj he
  have hm := t.offer_spec h hf hr (π:=H.tipCell d M L a j S (fun o => !(σ o)) o o')
    (Rat.le_trans hb hp)
  have hn := t.offer_spec h hf hr (π:=H.tipCell d M L a j S σ o o') (Rat.le_trans hb hs)
  exact t.direct_rule h hi ht hr hz hm hn (two_reaches he _) (two_reaches he _)
#print axioms double_rule

end Sampled
end ConstrainedForest.Instance.TrailSystem
