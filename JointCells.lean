import EndCapacity
/-! A two-cell lower bound by inclusion and exclusion at the original link weights. -/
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

def bothCuts (X U : I.Cut) (i : Edge I.Vertex) := straddles X i && straddles U i
def cell (r : Branch I.n) (X U : I.Cut) := H.poolMass d M r (bothCuts X U)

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
theorem cell_bits {π : Edge I.Vertex → Bool} (i : Edge I.Vertex) (U V : I.Cut) :
    ind (π i)+ind (straddles (cup U V) i) ≤
      1+ind (π i && straddles U i)+ind (π i && straddles V i) := by
  simp only [straddles,cup]
  cases π i <;> cases U i.1 <;> cases U i.2 <;> cases V i.1 <;> cases V i.2 <;> decide +kernel

theorem cell_cut (hr : r ∈ H.ordList L a) (X U V : I.Cut) :
    H.sourceCut d M r X+H.sourceCut d M r (cup U V) ≤
      H.nodeMass d M r+H.cell d M r X U+H.cell d M r X V := by
  rw [←t.bid_amount hr,←t.bid_amount hr,nodeMass,←H.local_load]
  simp only [cell,bothCuts,poolMass,pool,rs_filter,←rs_add]
  apply rs_mono
  intro i hi
  have hb := Rat.mul_le_mul_of_nonneg_right
    (cell_bits (π:=straddles X) (graphEnd (ends M) i) U V)
    (h.placed.local_rate_nn h.ready _ _ hi)
  rwa [Rat.add_mul,Rat.add_mul,Rat.add_mul,Rat.one_mul] at hb

omit t h in
theorem cell_symm (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (r : Branch I.n) (X U : I.Cut) :
    H.cell d M r X U = H.cell d M r U X := by
  unfold cell
  congr 1
  funext i
  unfold bothCuts
  rw [Bool.and_comm]

include hi in
theorem one_column (hj : j ∈ levels) (ho : o ∈ H.keptPosts d M L a j S)
    (hd : o' ∈ H.keptPosts d M L a j S) (hp : H.Partners d M L a j o r v)
    (hp' : H.Partners d M L a j o' r w) (b : Bool) :
    ∃ c, 800*betaAt j ≤ H.cell d M r (H.tip d M L a j S o b) (H.tip d M L a j S o' c) := by
  let X := H.tip d M L a j S o b
  have hr := (serving_ord ho hp).1
  have hu := t.tip_big h hi hj ho hp b
  have ht := t.tips_total h hi hj hd hp'
  have hc := t.cell_cut h hr X (H.tip d M L a j S o' true) (H.tip d M L a j S o' false)
  have hb := (show ∀ a b x y z s u : Rat, 0<b → 1000000000*u≤b → 4096*b≤2*x →
    1-7*b≤y → z≤1+u → x+y≤z+a+s → 800*b≤a ∨ 800*b≤s by intros;grind)
    _ _ _ _ _ _ _ (beta_pos j) (sub_unit hj) hu ht (t.rep_mass h hr).2 hc
  rcases hb with hx|hx
  · exact ⟨true,hx⟩
  exact ⟨false,hx⟩

end Sampled
end ConstrainedForest.Instance.TrailSystem
