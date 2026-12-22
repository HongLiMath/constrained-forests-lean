import PrincipalTally
/-! The tested three-color row for the mixed palette, using the exact credit for all principal groups. -/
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

def forkBrush (r : Branch I.n) (D₀ : Gates I) (A : I.Cut) (Z₀ : Fin 2 → I.Cut) (k : Key I) :=
  if k ∈ H.atSource d L a r then H.typePaint d r D₀ A k else H.brushChoice d M Z₀ k
def forkPaint (r : Branch I.n) (D₀ : Gates I) (A : I.Cut) (Z₀ : Fin 2 → I.Cut) :=
  H.mixPaint d M Z₀ (H.forkBrush d M L a r D₀ A Z₀)
def forkRows (r : Branch I.n) (D₀ : Gates I) (A : I.Cut) (Z₀ : Fin 2 → I.Cut) :=
  I.tripleRows ((H.forkPaint d M L a r D₀ A Z₀).original H d none)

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

omit t in
theorem principal_check (hx : H.Marking d M Z₀)
    (g : (H.mixPaint d M Z₀ Φ).Principal H d J Φ₀)
    (ht : I.Tested s.y (I.tripleRows ((H.mixPaint d M Z₀ Φ).original H d none)))
    (h0 : I.f (Z₀ 0)=true) (h1 : I.f (Z₀ 1)=true) (h2 : I.f (cup (Z₀ 0) (Z₀ 1))=true) :
    4 ≤ H.onColors d M Z₀ ink+5*(H.surpluses d M Z₀+
      rs (H.groups d) (fun k => H.localPaint d Z₀ k (Φ k)))+
      rs J (fun k => I.copySize*rs H.G ((H.mixPaint d M Z₀ Φ).credit H d Φ₀ k))+H.overhead s := by
  let B := H.mixPaint d M Z₀ Φ
  have hf : B.Fits H d ink := fits_dye h.ready _ _
  have hh := Rat.le_trans (h.triple_lower hx rfl hf ht h0 h1 h2) (g.lift hf h.good h.split h.placed)
  have hc := h.market_compare (A:=B) (X:=Z₀) rfl (plain _)
  have hb := h.first hx (A:=B) rfl
  have he : B.B₂ H d+B.B₃ H d+B.B₄ H d=
      rs (H.groups d) (fun k => H.localPaint d Z₀ k (Φ k)) := paint_identity Φ
  unfold Palette.error at hh
  exact (show ∀ a b c d f w x y z l : Rat, 4≤x+5*(a+b+c+d)+f+w → x≤y → a≤z → b+c+d=l →
    4≤y+5*(z+l)+f+w by intros;grind) _ _ _ _ _ _ _ _ _ _ hh hc hb he

omit t h in
theorem type_at (hk : k₀ ∈ H.atSource d L a r) :
    H.forkBrush d M L a r D₀ A Z₀ k₀=H.typePaint d r D₀ A k₀ := by
  rw [forkBrush,if_pos hk]

theorem principal_fits (hr : r ∈ H.ordList L a) (m : H.FourReady d M j r D₀ A)
    (hc : TypeColors D₀ Z₀) :
    (H.forkPaint d M L a r D₀ A Z₀).Principal H d (H.atSource d L a r)
      (H.greenDebt d r D₀ A) := by
  refine ⟨h.placed.groups_nodup.filter _,fun _ hk => (atSource_iff.mp hk).1,?_,?_⟩
  · intro k _ p _ hn
    rw [greenDebt,if_neg hn]
  intro k hk p hp hg v hv
  simp only [forkPaint,mixPaint,type_at hk,greenDebt,hg,if_true]
  exact t.type_transit h hr m hc hk hp hg hv

end Sampled
end ConstrainedForest.Instance.TrailSystem
