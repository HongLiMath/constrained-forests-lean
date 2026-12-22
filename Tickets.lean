import DiscountTrial
/-! Local labelled sources and their marginal inequalities for nonnegative edge prices. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (q : Branch I.n)

structure Tickets (w : Rat) (b : Law (Draw I)) : Prop where
  valid : b.Valid
  admissible : ∀ x, b.Occurs x → x.possible H d M q
  size : ∀ x, b.Occurs x → (x.full.length:Rat)+1=q.k
  loads : ∀ f, Nonnegative (H.localList d M q) f →
    b.mean (fun x => rs x.full f) ≤ (1+w)*H.localSpend d M q f

def usual (N : Decomposer (Link I)) (z : Rat) :=
  (H.pack d M N q z).push Draw.plain

variable {H d M L q} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {x : Draw I} {xs es : List (Link I)} {P : Position I} {v : Assignment I}
    {m : Branch I.n → Law (Draw I)} {y : I.Point}
variable {w z W C F : Rat} {a : I.Cut → Bool} {D : Branch I.n → Book I.n}
    {b : Law (Draw I)} {s : I.Site} {N : Decomposer (Link I)}

theorem Tickets.weaken (h : H.Placed d y) (hm : H.Ready M) (t : H.Tickets d M q z b)
    (hz : z ≤ w) : H.Tickets d M q w b := by
  refine ⟨t.valid,t.admissible,t.size,?_⟩
  intro f hf
  have hn := rs_nonneg (xs:=H.localList d M q) (f:=fun e => e.rate H*f e)
    (fun e he => Rat.mul_nonneg (h.local_rate_nn hm q e he) (hf _ he))
  exact Rat.le_trans (t.loads f hf) (Rat.mul_le_mul_of_nonneg_right
    (price_add Rat.le_refl hz) hn)

theorem plain_tickets {u : Law (List (Link I))} (hl : q.Legal) (hv : u.Valid)
    (ht : u.Supports ((ends M).candidate q.top q.classes (H.localList d M q)))
    (hc : Capacity (H.localList d M q) (fun e => (1+w)*e.rate H) u) :
    H.Tickets d M q w (u.push Draw.plain) := by
  refine ⟨hv.push _,?_,?_,?_⟩
  · rintro x ⟨i,hi,rfl⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    obtain ⟨_,hs,_,hg,_⟩ := ht _ hj
    exact ⟨hs,graph_joins hl (fun _ he => (List.mem_filter.mp (hs _ he)).2) hg,
      fun he => by contradiction⟩
  · rintro x ⟨i,hi,rfl⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact (ht _ hj).2.2.2.2.trans hl.rank_eq
  · intro f hf
    rw [mean_push]
    simpa only [localSpend,←rs_smul,←Rat.mul_assoc] using hc f hf

theorem Placed.usual_tickets (h : H.Placed d y) (hm : H.Ready M) (hl : q.Legal)
    (hs : sub q.top H.P) (hn : ConvexRecovery N) (hz : 0 ≤ z) (hz' : z < 1)
    (he : Strata.excess (H.market d M) q.top ≤ z) :
    H.Tickets d M q z (H.usual d M q N z) := by
  have ht := h.packing hm hl hs hn hz hz' he
  exact plain_tickets hl ht.valid ht.trees (h.marginals hm hl hs hn hz hz' he)
end ConstrainedForest.Instance.TrailSystem
