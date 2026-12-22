import ResidualTop
/-! Same-price refinement with one exceptional top and compact proper descendants. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)

def BigRule (r : Branch I.n) :=
  r = H.bigTop d M xs q N ∨ Compact q.p (H.smallSquare d M) r

variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn

include hb
theorem big_rows {r : I.Cut × Book I.n} (hr : r ∈ H.blockRows d M xs q N) :
    Layout (fun A => A ∈ q.kids) (Compact q.p (H.smallSquare d M)) r.1 r.2 := by
  have hl := (h.coarse.member _ hq).2.1
  rcases List.mem_append.mp hr with hx|hx
  · obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hx
    have hu := (mem_leftover.mp ha).1
    exact Layout.leaf (hl.live _ hu) hu
  · obtain ⟨W,hw,hx'⟩ := List.mem_flatMap.mp hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx'
    exact (h.strand_spec hm hq hn hb hw).entry h hm hl ha

theorem large_layout (xs : List (Link I)) :
    Layout (fun A => A ∈ q.kids) (H.BigRule d M xs q N) q.top (H.bigPlan d M xs q N) :=
  Layout.assemble (X:=H.blockRows d M xs q N) (key:=Prod.fst) (f:=Prod.snd)
    (h.bigTop_legal hm hq hn hb xs) (Or.inl rfl) rfl fun _ hr =>
      (h.big_rows hm hq hn hb hr).change fun _ _ he => Or.inr he

theorem large_price (xs : List (Link I)) :
    Layout (fun A => A ∈ q.kids) (fun r => r.p = q.p) q.top (H.bigPlan d M xs q N) := by
  apply (h.large_layout hm hq hn hb xs).change
  intro r _ hr
  rcases hr with rfl|hh
  · rfl
  · exact hh.same

theorem large_inserted {r : Branch I.n} (hr : r ∈ H.bigPlan d M xs q N)
    (hd : r.top ≠ q.top) : Compact q.p (H.smallSquare d M) r :=
  ((h.large_layout hm hq hn hb xs).member _ hr).2.2.resolve_left
    (fun he => hd (by rw [he]; rfl))

end Placed
end ConstrainedForest.Instance.TrailSystem
#print axioms ConstrainedForest.Instance.TrailSystem.Placed.large_layout
