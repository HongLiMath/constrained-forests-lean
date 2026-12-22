import RegionalColors
/-! The full vector charges tickets, while the long-link filter charges at most twice the extra cost. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : ConvexRecovery N)
include g h

theorem region_j_nn (hr : r ∈ H.sourceBook L a) : 0 ≤ H.sourceJ d M L a r :=
  rs_nonneg fun e he => Rat.mul_nonneg (h.placed.local_rate_nn h.ready r e he)
    (g.source_price_nn hr e he)

theorem region_j : rs (H.regionList L a) (H.sourceJ d M L a) ≤ H.Jall d M L a :=
  rs_included (g.plan.regional_layout.unique.filter _) (fun _ hr => (List.mem_filter.mp hr).1)
    (fun _ hr => g.region_j_nn h hr)

theorem region_extra : rs (H.regionList L a)
    (fun r => H.localSpend d M r (Link.extraCost H d)) ≤ H.Jex d M := by
  apply Rat.le_trans _ (g.plan.extra_total h.placed h.ready)
  apply rs_included (g.plan.regional_layout.unique.filter _) (fun _ hr => (List.mem_filter.mp hr).1)
  exact fun r _ => rs_nonneg fun i he => Rat.mul_nonneg
    (h.placed.local_rate_nn h.ready r i he) (i.extra_nn H d)

omit h in
theorem long_ticket (hr : r ∈ H.sourceBook L a) (he : e ∈ H.localList d M r)
    (hl : H.longTest d e=true) : e.ticket H d ≤ 2*e.extraCost H d := by
  obtain ⟨hp,hh⟩ := g.plan.regional_fee hr (e:=e) (List.mem_filter.mp he).2
  exact (show ∀ a b c : Rat, 0 < a → b=a+c → 10*a < b → b ≤ 2*c by intros;grind)
    _ _ _ hp hh (of_decide_eq_true hl)

theorem inner_bill (hf : H.TrailBound d) (hr : r ∈ H.sourceBook L a) (b : Bool) :
    linkCost d (H.regionDirect d M b r) ≤
      H.localSpend d M r (fun e => if b then 2*e.extraCost H d else e.ticket H d) := by
  obtain ⟨hs,hl,_⟩ := g.plan.legal hr
  rw [linkCost,ConstrainedForest.bill,regionDirect,rs_map,rs_filter,localSpend]
  apply rs_mono
  intro i hi
  have hn := h.placed.local_rate_nn h.ready r i hi
  have hy := Rat.le_trans (from_inventory hf hs hl hi).price (i.length_bound H d)
  cases b
  · rw [Bool.not_false,Bool.true_or,ind_true,Rat.one_mul]
    exact Rat.mul_le_mul_of_nonneg_left hy hn
  cases ho : H.longTest d i with
  | true =>
    rw [Bool.or_true,ind_true,Rat.one_mul]
    exact Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hy (g.long_ticket hr hi ho)) hn
  | false =>
    rw [Bool.not_true,Bool.false_or,ind_false,Rat.zero_mul]
    exact Rat.mul_nonneg hn (Rat.mul_nonneg (show (0:Rat) ≤ 2 by decide +kernel) (i.extra_nn H d))

end Prepared
end ConstrainedForest.Instance.TrailSystem
