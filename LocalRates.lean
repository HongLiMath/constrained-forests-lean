import TicketCost
/-! Whole-tree sources, choosing the usual local spanning-tree packing at every temporary region. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (q : Branch I.n)

def atRate (a : I.Cut → Bool) (z w : Rat) (q : Branch I.n) :=
  if a q.top then w else 2*z
def Rates (a : I.Cut → Bool) (z w : Rat) (m : Branch I.n → Law (Draw I)) :=
  ∀ q ∈ L, H.Tickets d M q (atRate a z w q) (m q)
def fillSources (a : I.Cut → Bool) (N : Decomposer (Link I)) (z : Rat)
    (m : Branch I.n → Law (Draw I)) (q : Branch I.n) :=
  if a q.top then m q else H.usual d M q N z

variable {H d M L q} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {x : Draw I} {xs es : List (Link I)} {P : Position I} {v : Assignment I}
    {m : Branch I.n → Law (Draw I)} {y : I.Point}
variable {w z W C F : Rat} {a : I.Cut → Bool} {D : Branch I.n → Book I.n}
    {b : Law (Draw I)} {s : I.Site} {N : Decomposer (Link I)}

theorem Rates.offers (hr : H.Rates d M L a z w m) : H.Offers d M L m :=
  ⟨fun _ hq => (hr _ hq).valid,fun _ hq => (hr _ hq).admissible⟩

theorem Rates.ceiling (hr : H.Rates d M L a z w m) (h : H.Placed d y) (hm : H.Ready M)
    (hw : 2*z ≤ w) (hq : q ∈ L) : H.Tickets d M q w (m q) := by
  apply Tickets.weaken h hm (hr _ hq)
  rw [atRate]
  split
  · exact Rat.le_refl
  · exact hw

theorem TrialPlan.filled (t : H.TrialPlan d M L a z D) (h : H.Placed d y) (hm : H.Ready M)
    (hi : H.TrialInput d M s L W C F z) (hn : ConvexRecovery N) (hz : 0 ≤ z) (hz' : z < 1)
    (ht : ∀ q ∈ L, a q.top = true → ∀ r ∈ D q, H.Tickets d M r w (m r)) :
    H.Rates d M (H.trialBook L a D) (later L a D) z w (H.fillSources d M (later L a D) N z m) := by
  intro r hr
  rw [fillSources,atRate]
  cases ha : later L a D r.top with
  | true =>
    obtain ⟨q,hq,hx⟩ := t.pass.source.mp ((t.active_eq ha).mp hr)
    exact ht q hq ((t.flag hq hx).symm.trans ha) r hx
  | false =>
    obtain ⟨hs,hl,_⟩ := t.legal hr
    exact Tickets.weaken h hm (h.usual_tickets hm hl hs hn hz hz' (t.region_degree hi hr ha))
      (by grind)
end ConstrainedForest.Instance.TrailSystem
