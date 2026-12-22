import TradeGraph
/-! Account for every removed old edge exactly once, and charge even unsuccessful attempts. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open BSet Planar Strata Kruskal Off FG Law
variable {I : Instance} {α : Type}

namespace Trades
variable {H : I.TrailSystem} {d : Table I.n} {M : Engine I} {L : Book I.n} {a : I.Cut → Bool}
    {j : Nat} {q r v w : Branch I.n} {S : Choice I} {s : I.Site} {W C F T : Rat}
    {A : Trades I α} {i k l : α} {m : Move I} {g : α → Option (Move I)}
    {e f : Edge I.Vertex} {X U V Y Z : I.Cut} {ρ : Rat}

open Sampled
variable [DecidableEq α] {G : Graph I.Vertex}

variable (t : H.Sampled d M L a W S) (c : Correct H d M L a S A)
    (hd : Law.Draw A.slots (fun i => Law.thin ρ (A.law i)) g) (b : Assembled H d M L a S A g G)
include c hd

theorem debit_bound :
    rs (A.paid g) (actualFee d) ≤ rs (A.changed g) Branch.p +
      rs A.slots (fun i => offValue (A.contest.fee i) (g i)) := by
  have hm : ∀ i ∈ A.slots, 0 ≤ offValue (A.contest.fee i) (g i) := by
    intro i hi
    cases he : g i with
    | none => exact Rat.le_refl
    | some m =>
      have hh := hd i hi
      rw [he] at hh
      exact (c.changes i hi m (thin_occurs hh)).nonneg
  rw [paid,changed,rs_flat,rs_flat]
  apply Rat.le_trans _ (Rat.add_le_add_left.mpr (rs_included
    (xs:=A.active g) (c.distinct.filter _) (fun _ hi => active_in hi) hm))
  rw [←rs_add]
  apply rs_mono
  intro i hi
  rw [active_move hi]
  exact (picked_change c hd hi).budget

omit hd in
include t in
theorem returned (hn : Nonneg H.P d) (hf : H.TrailBound d) (g : α → Option (Move I)) :
    rs (oldPart H d M L a S A g) (H.roadFee d) + rs (A.eraseList g) Branch.p ≤
      H.sampleBill d L a S := by
  have ha := c.toOrganization.all_old g
  rw [←t.face_sum ha.incl]
  exact Rat.le_trans (price_add (rs_mono (fun _ _ => H.cheap_road _ _))
    (rs_mono (fun _ he => (t.face_on ha.incl he).2)))
    (Rat.le_trans (Restore.delete_split (t.edge_simple ha) (t.tree_nn hn)) (t.tree_bound hf))

include t in
theorem compare (hn : Nonneg H.P d) (hf : H.TrailBound d)
    (ha : Assessed H d C F (oldPart H d M L a S A g) (A.paid g)) :
    rs A.slots (fun i => rs (A.contest.saved g i) A.contest.value) ≤ H.baseGap d L a S C F +
      rs A.slots (fun i => offValue (A.contest.fee i) (g i)) := by
  have he := ha (old_support t g) (paid_support c hd) (fun _ => resulting t c hd)
  have hu := returned t c hn hf g
  rw [eraseList,rs_append,removed,rs_flat] at hu
  exact (show ∀ f c x y s a b z : Rat, f ≤ c+x+y → x+(a+b) ≤ s → y ≤ a+z →
    b ≤ c+s-f+z by intros;grind) _ _ _ _ _ _ _ _ he hu (debit_bound c hd)
#print axioms compare

end Trades
end ConstrainedForest.Instance.TrailSystem
