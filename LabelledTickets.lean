import RecoverShapes
/-! Exact link marginals for the final mixture, and hence a ticket certificate for the trial. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n)

variable {H d M q} {r : Branch I.n} {A B C : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {L : Book I.n} {U V : Position I}
    {G T : FG.Graph I.Cut} {v : FG.Edge I.Cut} {t p j w : Rat}
    {g : FG.Edge I.Cut → Link I} {xs : List (Link I)}
open Cuts Allocation
variable {b η : Rat} {K : Nat} {N : Decomposer (Link I)} {l : Request I} {x : Draw I}

namespace Funded
variable (u : H.Funded d M q G t p w) (hn : ConvexRecovery N)
include u hn

theorem marginals (f : Link I → Rat) :
    (H.labelled d M q G p N).mean (fun x => rs x.full f) =
      (1/H.ratio d M q)*H.localSpend d M q f := by
  have h1 : ∀ l ∈ requests q G, (H.asked d M q G l).mean (fun x => rs x.full f) =
      rs (H.localList d M q) (fun i => H.askMass d M q G l i*f i) := by
    intro l hl
    simp only [asked,Law.mean_push,mark_full]
    exact u.supply.figure_cost (u.allowed _ hl).1 f
  rw [labelled,Law.mean_mix,rs_congr h1,Law.mean_push]
  change _ + _ * (H.leftLaw d M q G p N).mean (fun x => rs x f) = _
  rw [(u.recovered hn).2 f]
  exact u.reserve.balance f

theorem tickets : H.Tickets d M q w (H.labelled d M q G p N) := by
  refine ⟨(u.mixture hn).valid,fun _ hx => (u.sample hn hx).1,
    fun _ hx => (u.sample hn hx).2,?_⟩
  intro f hf
  rw [u.marginals hn]
  exact Rat.mul_le_mul_of_nonneg_right u.factor (rs_nonneg fun _ hi =>
    Rat.mul_nonneg (u.supply.rates _ hi) (hf _ hi))

theorem leaf_chance (hp : Intact q.kids G) (hm : 3 ≤ q.kids.length) (ha : A ∈ q.kids) :
    p ≤ (H.labelled d M q G p N).event (fun x => decide (arrivals x.full A=1)) := by
  have hl := requests_single hp hm ha
  apply (u.mixture hn).guarantees hl
  rintro x ⟨i,hi,rfl⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact decide_eq_true (u.supply.leaf (u.allowed _ hl).1 hj)
#print axioms tickets

end Funded
end ConstrainedForest.Instance.TrailSystem
