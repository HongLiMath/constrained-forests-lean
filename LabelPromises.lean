import LabelledTickets
/-! The labelled law puts the promised probability on a successful deletion for each safe, unused pair. -/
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

variable {m : Branch I.n → Law (Draw I)}

theorem release_works (es : List (Link I)) (ha : attached xs q A = false)
    (hb : attached xs q B = false) :
    works q (markDraw (release I A B) true es) xs = true := by
  unfold release
  split
  · simp [works,markDraw,Draw.armed,quiet,ha,hb]
  · split <;> simp [works,markDraw,Draw.armed,quiet,ha,hb]

theorem Funded.promised (u : H.Funded d M q G t p w) (hn : ConvexRecovery N)
    (he : m q = H.labelled d M q G p N) (hm : 3 ≤ q.kids.length) :
    Promised q m p (safeEdges q.kids G) := by
  intro A B hab xs ha hb
  have hl := requests_pair u.supply.legal hm hab
  rw [chance,he]
  apply (u.mixture hn).guarantees hl
  rintro x ⟨i,hi,rfl⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact release_works j.val ha hb

theorem escape_many (hl : q.Legal) (hg : Escapes q G 2) : 3 ≤ q.kids.length := by
  apply Decidable.byContradiction
  intro hn
  obtain ⟨A,ha,_,_,_,hx,_⟩ := hg q.kids ⟨hl.unique,Cuts.whole _⟩ (by omega)
  exact hx ha

theorem TrialPlan.paid_pair {z : Rat} {a : I.Cut → Bool} {D : Branch I.n → Book I.n}
    (v : H.TrialPlan d M L a z D) (h : H.Placed d y) (hm : H.Ready M)
    (hr : H.Rates d M (H.trialBook L a D) (later L a D) z w m)
    (hq : q ∈ H.trialBook L a D) (hw : 2*z ≤ w) (hw' : 0 ≤ w) (he : 100*w ≤ 1)
    (ht : 100*Strata.excess (H.market d M) q.top ≤ 1)
    (u : H.Funded d M q G t p w) (hn : ConvexRecovery N)
    (hm' : m q = H.labelled d M q G p N) (hg : Evades q.kids (safeEdges q.kids G) 2) :
    p/4 ≤ earnedProb (H.trialBook L a D) q m :=
  v.avoid_two h hm hr hq hw hw' he ht (Rat.le_of_lt u.reserve.price)
    (u.promised hn hm' (escape_many u.supply.legal hg)) hg
#print axioms TrialPlan.paid_pair
end ConstrainedForest.Instance.TrailSystem
