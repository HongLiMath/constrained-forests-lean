import BuyTicket
/-! Sum the two child allowances at each ordinary merger, and charge all premiums once globally. -/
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

omit h in
theorem parent_budget (hr : r ∈ H.sourceBook L a) :
    rs r.kids (fun _ => H.childBudget d M L a r)=
      2*buyCap*sourceFace (sourceFlag L a) r + 2*buyScale*
        (if sourceFlag L a r.top then H.sourceJ d M L a r else 0) := by
  rw [rs_const,childBudget,sourceFace]
  cases hb : sourceFlag L a r.top with
  | false => simp
  | true =>
    rw [t.ord_len (ordinary_iff.mpr ⟨hr,hb⟩)]
    simp only [↓reduceIte]
    change 2*(_+_)=_
    rw [Rat.mul_add,←Rat.mul_assoc,←Rat.mul_assoc 2 buyScale]

theorem buy_budget :
    rs (rises (H.sourceBook L a)) (fun o =>
      (H.buyLaw d M L a S o).mean (fun l => rs l (Link.ticket H d))) ≤
        2*buyCap*H.Wzero L a + 2*buyScale*H.Jex d M := by
  refine Rat.le_trans (rs_mono fun _ ho => t.buy_ticket h ho) ?_
  apply Rat.le_trans _ (price_add Rat.le_refl (Rat.mul_le_mul_of_nonneg_left
    (t.prepared.sourceJ_ordinary h) (Rat.mul_nonneg (by decide +kernel)
      (Rat.le_of_lt buy_scale_pos))))
  rw [rise_sum,Wzero,Jordinary,←rs_smul,←rs_smul,←rs_add]
  apply rs_mono
  intro r hr
  rw [t.parent_budget hr]
  exact Rat.le_refl
#print axioms buy_budget

end Sampled
end ConstrainedForest.Instance.TrailSystem
