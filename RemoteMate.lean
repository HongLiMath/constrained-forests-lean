import FarRequests
/-! Two requests to the same principal are disjoint. An edge of either partner entering its block misses the other block. -/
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

theorem inbox_apart (hj : j ∈ levels) (ho : o ∈ H.inbox d M L a j S r)
    (hd : o' ∈ H.inbox d M L a j S r) (hn : o≠o') : disj o.child o'.child :=
  t.blocks_separate h hi hj (retained_post (in_kept ho)) (retained_post (in_kept hd))
    (in_partner ho) (in_partner hd) (Ne.symm hn)

theorem opposing_owner (hj : j ∈ levels) (ho : o ∈ H.inbox d M L a j S r)
    (hd : o' ∈ H.inbox d M L a j S r) (hn : o≠o') (hx : o.child x=true)
    (hz : o'.child z=true) : r.owns (some x) (some z)=true := by
  obtain ⟨U,hu,hx'⟩ := t.serving_child (in_kept ho) (in_partner ho)
  obtain ⟨V,hv,hz'⟩ := t.serving_child (in_kept hd) (in_partner hd)
  have hh := t.opposite_children h hi hj (in_kept ho) (in_kept hd)
    (in_partner ho) (in_partner hd) (Ne.symm hn) hu hv hx' hz'
  exact (t.ord_legal (in_ord ho)).owns_of hu hv hh (hx' x hx) (hz' z hz)

theorem mate_clear (hj : j ∈ levels) (ho : o ∈ H.inbox d M L a j S r)
    (hd : o' ∈ H.inbox d M L a j S r) (hn : o≠o')
    (he : (H.mate d M L a j o r).owns (some x) (some z)=true)
    (hx : o.child x=true) : o'.child z=false := by
  apply Bool.eq_false_iff.mpr
  intro hz
  have hr := (serving_ord (in_kept ho) (partner_swap (in_partner ho))).1
  exact partner_apart (in_partner ho) (t.joined.unique_owner (ordinary_iff.mp (in_ord ho)).1
    (ordinary_iff.mp hr).1 (t.opposing_owner h hi hj ho hd hn hx hz) he)

theorem mate_injective (hj : j ∈ levels) (ho : o ∈ H.inbox d M L a j S r)
    (hd : o' ∈ H.inbox d M L a j S r)
    (he : H.mate d M L a j o r=H.mate d M L a j o' r) : o=o' := by
  apply Classical.byContradiction
  intro hn
  have hm := partner_swap (in_partner ho)
  have hx := t.serving_cross (in_kept hd) (partner_swap (in_partner hd))
  rw [←he] at hx
  have hu := (serving_ord (in_kept ho) hm).1
  obtain ⟨x,z,hz,hx',hh⟩ := t.straddle_order hu (t.rep_owner hu) (t.serving_cross (in_kept ho) hm)
  have hv := t.inbox_apart h hi hj ho hd hn x hx'
  have ht := t.mate_clear h hi hj ho hd hn hz hx'
  rcases hh with ha|ha <;> simp [ha,straddles,hv,ht] at hx

end Sampled
end ConstrainedForest.Instance.TrailSystem
