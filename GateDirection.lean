import FineTips
/-! Orient each fine group by the binary child holding the left request. Both ends then agree with their gate when the corresponding unions are hit. -/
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

def gateChild (r : Branch I.n) (U : I.Cut) :=
  (r.kids.find? (fun A => coveredBy U A)).getD nil
def Gates.leftArea (D : Gates I) := cup (D.left true) (D.left false)
def Gates.rightArea (D : Gates I) := cup (D.right true) (D.right false)
structure GatePosition (A : I.Cut) (D : Gates I) : Prop where
  first : sub D.leftArea A
  second : disj D.rightArea A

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
theorem gateChoice (hr : ∃ A ∈ r.kids, sub U A) :
    gateChild r U ∈ r.kids ∧ sub U (gateChild r U) := by
  unfold gateChild
  cases he : r.kids.find? (fun A => coveredBy U A) with
  | none =>
    obtain ⟨A,ha,hs⟩ := hr
    have hh := List.find?_eq_none.mp he _ ha
    rw [covered_iff.mpr hs] at hh
    contradiction
  | some A => exact ⟨List.mem_of_find?_eq_some he,covered_iff.mp (List.find?_some he)⟩

theorem gate_position (hj : j ∈ levels) (he : H.inbox d M L a j S r=[o,o']) :
    gateChild r o.child ∈ r.kids ∧ sub o.child (gateChild r o.child) ∧
      disj o'.child (gateChild r o.child) := by
  obtain ⟨ho,hd⟩ := pair_members he
  obtain ⟨ha,hs⟩ := gateChoice (t.serving_child (in_kept ho) (in_partner ho))
  obtain ⟨V,hv,hv'⟩ := t.serving_child (in_kept hd) (in_partner hd)
  have hn := t.opposite_children h hi hj (in_kept ho) (in_kept hd) (in_partner ho)
    (in_partner hd) (Ne.symm (t.pair_ne he)) ha hv hs hv'
  exact ⟨ha,hs,fun x hx => Bool.eq_false_iff.mpr fun h' =>
    hn ((t.ord_legal (in_ord ho)).separate _ ha _ hv x h' (hv' _ hx))⟩

omit hi in
theorem fine_direction (hr : r ∈ H.ordList L a) (hk : k₀ ∈ H.atSource d L a r) (ha : A ∈ r.kids) :
    sub (H.fineSide d k₀ (A k₀.2)) A ∧ disj (H.fineSide d k₀ (!(A k₀.2))) A := by
  obtain ⟨hk,he⟩ := atSource_iff.mp hk
  obtain ⟨v,_,hv,hv'⟩ := t.prepared.group_source h.placed.toPriced hk
  have hvr := Option.some.inj (hv.symm.trans he)
  subst v
  have hh (x z : I.Vertex) (hx : H.fineSide d k₀ false x=true) (hz : H.fineSide d k₀ true z=true) :
      A x≠A z := binary_port (t.ord_legal hr) (t.ord_len hr) ha (hv' false _ _ hx hz)
  have hu : H.fineSide d k₀ false k₀.1=true := h.placed.anchor_mem hk false
  have hw : H.fineSide d k₀ true k₀.2=true := h.placed.anchor_mem hk true
  have hm := hh _ _ hu hw
  cases hb : A k₀.2 with
  | false =>
    constructor
    · intro x hx
      have := hh x _ hx hw
      cases hy : A x <;> grind
    intro x hx
    have := hh _ x hu hx
    cases hy : A x <;> grind
  | true =>
    constructor
    · intro x hx
      have := hh _ x hu hx
      cases hy : A x <;> grind
    intro x hx
    have := hh x _ hx hw
    cases hy : A x <;> grind

end Sampled
end ConstrainedForest.Instance.TrailSystem
