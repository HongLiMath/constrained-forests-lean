import SingleRequest
/-! Deterministic matching in the two by two capacity table. Every row and every column has a large entry. -/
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

def diagonal (r : Branch I.n) (o o' : Rise I.n) := decide
  (800*betaAt j ≤ H.cell d M r (H.tip d M L a j S o true) (H.tip d M L a j S o' true) ∧
   800*betaAt j ≤ H.cell d M r (H.tip d M L a j S o false) (H.tip d M L a j S o' false))
def endsAt (r : Branch I.n) (o o' : Rise I.n) (u : Rise I.n) :=
  if u=o then true else H.diagonal d M L a j S r o o'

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
theorem table_two (f : Bool → Bool → Prop)
    (hr : ∀ b, ∃ c, f b c) (hc : ∀ c, ∃ b, f b c) :
    (f true true ∧ f false false) ∨ (f true false ∧ f false true) := by
  have row (b : Bool) : f b true ∨ f b false := by
    obtain ⟨c,hc⟩ := hr b
    cases c <;> simp [hc]
  have col (c : Bool) : f true c ∨ f false c := by
    obtain ⟨b,hb⟩ := hc c
    cases b <;> simp [hb]
  have h1 := row true
  have h2 := row false
  have h3 := col true
  have h4 := col false
  grind

omit t h hi in
theorem pair_members (he : H.inbox d M L a j S r=[o,o']) :
    o ∈ H.inbox d M L a j S r ∧ o' ∈ H.inbox d M L a j S r := by simp [he]

omit h hi in
theorem pair_ne (he : H.inbox d M L a j S r=[o,o']) : o≠o' := by
  have hs := t.inbox_simple r j
  simpa [he] using hs

theorem match_size (hj : j ∈ levels) (he : H.inbox d M L a j S r=[o,o']) :
    let σ := H.endsAt d M L a j S r o o'
    800*betaAt j ≤ H.cell d M r (H.tip d M L a j S o (σ o)) (H.tip d M L a j S o' (σ o')) ∧
    800*betaAt j ≤ H.cell d M r (H.tip d M L a j S o (!(σ o))) (H.tip d M L a j S o' (!(σ o'))) := by
  let f := fun b c => 800*betaAt j ≤ H.cell d M r (H.tip d M L a j S o b) (H.tip d M L a j S o' c)
  obtain ⟨ho,hd⟩ := pair_members he
  have hh := table_two f
    (t.one_column h hi hj (in_kept ho) (in_kept hd) (in_partner ho) (in_partner hd)) (by
      intro c
      obtain ⟨b,hb⟩ := t.one_column h hi hj (in_kept hd) (in_kept ho) (in_partner hd) (in_partner ho) c
      exact ⟨b,by rw [cell_symm] at hb;exact hb⟩)
  simp only [endsAt,if_true,if_neg (Ne.symm (t.pair_ne he)),Bool.not_true]
  change f true (H.diagonal d M L a j S r o o') ∧ f false (!(H.diagonal d M L a j S r o o'))
  by_cases hu : f true true ∧ f false false
  · have h' : H.diagonal d M L a j S r o o'=true := decide_eq_true hu
    rw [h'];exact hu
  have h' : H.diagonal d M L a j S r o o'=false := decide_eq_false hu
  rw [h'];exact hh.resolve_left hu

end Sampled
end ConstrainedForest.Instance.TrailSystem
