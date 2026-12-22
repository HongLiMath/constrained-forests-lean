import CollarBill
/-! Separate the modified source from all sources using the ordinary color menu. -/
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

def restPaint (r : Branch I.n) (Z₀ : Fin 2 → I.Cut) :=
  rs (without (H.sourceBook L a) r) (H.sourcePaint d M L a Z₀)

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

theorem paint_split (hr : r ∈ H.ordList L a) (D₀ : Gates I) (A : I.Cut) (Z₀ : Fin 2 → I.Cut) :
    let Φ := H.forkBrush d M L a r D₀ A Z₀
    rs (H.groups d) (fun k => H.localPaint d Z₀ k (Φ k)) =
    H.restPaint d M L a r Z₀+rs (H.atSource d L a r) (fun k => H.localPaint d Z₀ k (Φ k)) := by
  intro Φ
  rw [←t.prepared.by_source h,←rs_omit (show (H.sourceBook L a).Nodup from t.prepared.plan.regional_layout.unique) (ordinary_iff.mp hr).1]
  apply congrArg (· + _)
  apply rs_congr
  intro q hq
  unfold sourcePaint
  apply rs_congr
  intro k hk
  have hn : k∉H.atSource d L a r := fun h' => (mem_without.mp hq).2
    (Option.some.inj ((atSource_iff.mp hk).2.symm.trans (atSource_iff.mp h').2))
  unfold Φ
  rw [forkBrush,if_neg hn]
  rfl

theorem central_price (hr : r ∈ H.ordList L a) (hl : H.lossMark d M L a r=false)
    (m : H.FourReady d M j r D₀ A) (Z₀ : Fin 2 → I.Cut) :
    let Φ := H.forkBrush d M L a r D₀ A Z₀
    5*rs (H.atSource d L a r) (fun k => H.localPaint d Z₀ k (Φ k))+
    rs (H.atSource d L a r) (fun k => I.copySize*rs H.G
      ((H.mixPaint d M Z₀ Φ).credit H d (H.greenDebt d r D₀ A) k)) ≤
    132*betaAt j+12*uPower 90+52000*uPower 30+20*χ := by
  intro Φ
  rw [←rs_smul,←rs_add]
  have ho := rs_mono (xs:=H.atSource d L a r) (fun _ hk =>
    credit_effect (Z₀:=Z₀) (M:=M) (atSource_iff.mp hk).1 (H.greenDebt d r D₀ A) Φ)
  apply Rat.le_trans ho
  rw [rs_add,rs_smul _ 10]
  apply price_add
  · apply Rat.le_trans _ (t.full_tolls h hr hl m)
    apply rs_mono
    intro k hk
    unfold Φ
    rw [type_at hk]
    exact Rat.le_refl
  exact (show ∀ x y : Rat, x≤2*y → 10*x≤20*y by intros;grind) _ _ (t.collar_total h hr)

end Sampled
end ConstrainedForest.Instance.TrailSystem
