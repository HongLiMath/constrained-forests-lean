import Tickets
/-! At an active merger the price part is deterministic. At a regional merger only the low inflation applies. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (q : Branch I.n)

variable {H d M L q} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {x : Draw I} {xs es : List (Link I)} {P : Position I} {v : Assignment I}
    {m : Branch I.n → Law (Draw I)} {y : I.Point}
variable {w z W C F : Rat} {a : I.Cut → Bool} {D : Branch I.n → Book I.n}
    {b : Law (Draw I)} {s : I.Site} {N : Decomposer (Link I)}

namespace TrialPlan
variable (t : H.TrialPlan d M L a z D) (hr : q ∈ H.trialBook L a D)
include t hr

theorem active_ticket (ha : later L a D q.top = true) (ht : H.Tickets d M q w b) :
    b.mean (H.sticker d) ≤ q.tax (fun x => x)+(1+w)*H.localSpend d M q (Link.extraCost H d) := by
  have he : b.mean (H.sticker d) =
      b.mean (fun x => q.tax (fun x => x)+rs x.full (Link.extraCost H d)) := by
    apply mean_on
    intro x hx
    have hh : (x.full.length:Rat)=q.k-1 := by have := ht.size _ hx; grind
    have hg : H.sticker d x = rs x.full (fun i => q.p + i.extraCost H d) := by
      apply rs_congr
      intro i hi
      have hl := (List.mem_filter.mp ((ht.admissible _ hx).1 _ hi)).2
      exact (t.regional_fee hr hl).2.trans (congrArg (·+i.extraCost H d) (t.active_fee hr ha hl).1)
    rw [hg,rs_add,rs_const,hh]
    rfl
  rw [he,mean_add,ht.valid.constant]
  exact price_add Rat.le_refl (ht.loads _ (fun i _ => i.extra_nn H d))

theorem regional_ticket (ht : H.Tickets d M q (2*z) b) :
    b.mean (H.sticker d) ≤ (1+2*z)*(H.nominal d M q+H.localSpend d M q (Link.extraCost H d)) := by
  have hn : Nonnegative (H.localList d M q) (Link.ticket H d) := by
    intro e he
    exact Rat.le_trans (Rat.le_of_lt
      (t.regional_fee hr (List.mem_filter.mp he).2).1) (e.ticket_ge H d)
  have hh : H.localSpend d M q (Link.ticket H d) =
      H.nominal d M q+H.localSpend d M q (Link.extraCost H d) := by
    rw [nominal,← localSpend_add]
    apply rs_congr
    intro i hi
    rw [(t.regional_fee hr (List.mem_filter.mp hi).2).2]
  rw [← hh]
  exact ht.loads _ hn
end TrialPlan
end ConstrainedForest.Instance.TrailSystem
