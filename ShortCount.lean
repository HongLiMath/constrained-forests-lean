import WalkCount
/-! The private-cut proof yields the stronger bound 16k+4s, hence the required 30(k+s). -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

open Prepared
variable {G : Graph I.Vertex}

omit t h in
theorem child_degrees (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (r : Branch I.n) :
    rs r.kids (H.bar d M)=2*r.k+income (H.market d M) r := by
  have he : income (H.market d M) r = rs r.kids (H.bar d M) - r.k*2 := by
    rw [income]
    calc
      _ = rs r.kids (fun A => H.bar d M A-2) := rs_congr fun A _ => excess_bar H d M A
      _ = _ := by rw [rs_sub,rs_const];rfl
  rw [he]
  exact (show ∀ x y : Rat, x=2*y+(x-y*2) by intros;grind) _ _

theorem short_count (hr : r ∈ hiddenBook L a) :
    ((H.atHidden d M L a S r).length:Rat) ≤ 16*r.k+4*income (H.market d M) r := by
  have hr' := (hidden_iff.mp hr).1
  have hg := t.prepared.backup_connector h hr'
  have hl := (t.prepared.history.member _ hr').2.1
  rw [atHidden,length_flat_sum]
  have he := rs_mono (fun A ha => t.short_child h hr ha)
  rw [rs_add,rs_smul,rs_smul,hg.anchors_total hl,child_degrees] at he
  exact Rat.le_trans he ((show ∀ k s : Rat, 4*(2*(k-1))+4*(2*k+s) ≤ 16*k+4*s by
    intros;grind) _ _)

theorem segment_bound (hr : r ∈ hiddenBook L a) :
    ((H.atHidden d M L a S r).length:Rat) ≤ 30*(r.k+income (H.market d M) r) := by
  obtain ⟨hs,hl,_⟩ := t.prepared.history.member _ (hidden_iff.mp hr).1
  exact (show ∀ k s x : Rat, 2 ≤ k → 0 ≤ s → x ≤ 16*k+4*s → x ≤ 30*(k+s) by intros;grind)
    _ _ _ hl.arity_ge (income_nn (h.placed.market_ok h.ready) hs hl) (t.short_count h hr)
#print axioms segment_bound

end Sampled
end ConstrainedForest.Instance.TrailSystem
