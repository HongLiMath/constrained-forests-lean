import PortDraw
/-! Pool endpoint weights add to the original crossing capacity on a side containing at most one endpoint of each link. -/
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

def portQuota (r : Branch I.n) (x : I.Vertex) :=
  rs (H.localList d M r) fun e =>
    (ind (decide ((ends M).left e=x))+ind (decide ((ends M).right e=x)))*e.rate H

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
theorem portQuota_nn (r : Branch I.n) (x : I.Vertex) : 0≤H.portQuota d M r x :=
  rs_nonneg fun e he => Rat.mul_nonneg (Rat.add_nonneg (ind_nonneg _) (ind_nonneg _))
    (h.placed.local_rate_nn h.ready r e he)

omit t h in
theorem unit_sum (X : I.Cut) (x : I.Vertex) :
    rs (verts X) (fun y => ind (decide (x=y)))=ind (X x) := by
  by_cases hh : X x=true
  · rw [rs_single (verts_distinct X) (mem_verts.mpr hh) (fun y _ hn => by simp [Ne.symm hn])]
    simp [hh]
  rw [rs_eq_zero]
  · simp [hh]
  intro y hy
  have hn : x≠y := fun h => hh (h.symm ▸ mem_verts.mp hy)
  simp [hn]

omit h in
theorem portQuota_total (hr : r ∈ H.ordList L a) (hs : Upstream r X) :
    rs (verts X) (H.portQuota d M r)=H.sourceCut d M r X := by
  rw [←t.bid_amount hr,poolMass,pool,rs_filter]
  unfold portQuota
  rw [rs_swap]
  apply rs_congr
  intro e he
  rw [rs_mul,rs_add,unit_sum,unit_sum]
  have hz := (List.mem_filter.mp he).2
  obtain ⟨h1,h2,_⟩ := end_info M (t.ord_legal hr) (e:=e) hz
  have hu := hs _ _ hz
  rw [h1,h2] at hu
  have ha : X ((ends M).left e)=true → X ((ends M).right e)=true → False := hu
  congr 1
  change _ = ind (X ((ends M).left e) != X ((ends M).right e))
  cases hx : X ((ends M).left e) <;> cases hy : X ((ends M).right e) <;>
    first | decide +kernel | exact False.elim (ha hx hy)

omit h in
theorem portQuota_flip (hr : r ∈ H.ordList L a) (X : I.Cut) :
    H.sourceCut d M r (compl X)=H.sourceCut d M r X := by
  rw [←t.bid_amount hr,←t.bid_amount hr]
  have he : straddles (compl X)=straddles X := by
    funext i
    simp [straddles,compl]
  rw [he]

end Sampled
end ConstrainedForest.Instance.TrailSystem
