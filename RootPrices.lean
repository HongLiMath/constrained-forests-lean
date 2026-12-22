import RootCorrect
/-! Joint crossing probabilities and expenditures for the two visible-root replacements. -/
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

variable {A₀ : Trades I (Rise I.n)} {π' : Edge I.Vertex → Bool} (hf : H.TrailBound d)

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

omit t h in
theorem pair_scale {a b : Rat} (ha : 0≤a) (hb : 0≤b) : a+b≤32*(a+b) := by grind

omit t h in
theorem pair_occurs (hu : A₀.used o=[v,r]) (hn : v≠r) (hm : m₁.Valid) (hm' : m₂.Valid)
    (X : I.Cut) : (m₁.combine m₂ (topMove v)).event (A₀.disturbed X o) ≤
      m₁.event (fun b => straddles X b.edge)+m₂.event (fun b => straddles X b.edge) := by
  apply combine_event hm hm'
  intro x _ y _
  rw [disturbed,pair_exposed hu hn]
  simp only [List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true]
  exact id

omit t h in
theorem pair_merge {a b x y z ρ : Rat} (hn : 0≤ρ) (he : z≤x+y) (hx : ρ*x≤a) (hy : ρ*y≤b)
    (ha : 0≤a) (hb : 0≤b) : ρ*z ≤ 32*(a+b) := by
  have hu := Rat.mul_le_mul_of_nonneg_left he hn
  rw [Rat.mul_add] at hu
  exact Rat.le_trans (Rat.le_trans hu (price_add hx hy)) (pair_scale ha hb)

omit t h in
theorem supply_pair (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (X : I.Cut)
    (hu : A₀.used o=[v,r]) :
    supply H d M A₀ X o = H.sourceCut d M v X+H.sourceCut d M r X := by
  unfold supply
  rw [hu]
  exact (show ∀ (f : Branch I.n → Rat) (a b : Branch I.n), rs [a,b] f=f a+f b by
    intros; simp only [rs_cons,rs_nil,Rat.add_zero]) (fun z => H.sourceCut d M z X) v r

omit t in
theorem pair_traffic (hu : A₀.used o=[v,r]) (hn : v≠r)
    (u : H.BidLaw d M L a j v π m₁) (w : H.BidLaw d M L a j r π' m₂) (X : I.Cut) :
    betaAt j*(m₁.combine m₂ (topMove v)).event (A₀.disturbed X o) ≤
      32*supply H d M A₀ X o := by
  have he := pair_occurs hu hn u.valid w.valid X
  rw [supply_pair H d M X hu]
  exact pair_merge (Rat.le_of_lt (beta_pos j)) he (u.crosses X) (w.crosses X)
    (h.source_nonneg _ _) (h.source_nonneg _ _)

theorem pair_expense (hv : v ∈ H.ordList L a) (hr : r ∈ H.ordList L a)
    (u : H.BidLaw d M L a j v π m₁) (w : H.BidLaw d M L a j r π' m₂) :
    betaAt j*((m₁.combine m₂ (topMove v)).mean Move.debit-0) ≤
      32*rs [v,r] (H.sourceJ d M L a) := by
  have he : (m₁.combine m₂ (topMove v)).mean Move.debit ≤ m₁.mean Bid.excess + m₂.mean Bid.excess :=
    combine_bound u.valid w.valid (fun _ _ _ _ => Rat.le_refl)
  have hb := Rat.mul_le_mul_of_nonneg_left he (Rat.le_of_lt (beta_pos j))
  rw [Rat.mul_add] at hb
  simp only [show ∀ x : Rat,x-0=x by intros;grind,rs_cons,rs_nil,Rat.add_zero]
  exact Rat.le_trans (Rat.le_trans hb (price_add u.fee w.fee))
    (pair_scale (t.prepared.region_j_nn h (ordinary_iff.mp hv).1)
      (t.prepared.region_j_nn h (ordinary_iff.mp hr).1))

end Sampled
end ConstrainedForest.Instance.TrailSystem
