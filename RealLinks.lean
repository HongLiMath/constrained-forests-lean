import ZeroRoads
/-! Check endpoint membership and a chart-distance bound for each
selected physical trail, table link and backup link. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
structure Actual (e : Link I) : Prop where
  source : e.src = some ((ends M).left e)
  target : e.dst = some ((ends M).right e)
  left : H.P ((ends M).left e) = true
  right : H.P ((ends M).right e) = true
  price : d ((ends M).left e) ((ends M).right e) ≤ e.length H d

def TrailBound := ∀ p ∈ H.G, ∀ a b, p.src = some a → p.dst = some b →
    H.P a = true → H.P b = true → d a b ≤ H.pathCost p
def realizable := ∀ i ∈ xs, H.Actual d M i
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}

theorem Priced.path_source (h : H.Priced d) (hq : q ∈ H.book d)
    {p : Trail I} (he : Link.path p ∈ H.allowed d M q) : p ∈ H.G := by
  have ha := h.allowed_sub hq _ he
  rcases List.mem_append.mp ha with ht|ht
  · simpa [inventory] using (List.mem_filter.mp ht).1
  · have hh := from_reserve H (h.coarse.member _ hq).2.1 ((h.emergency_tree hq M).2.1 _ ht)
    exact False.elim (Bool.noConfusion (show false = true from hh.1))

theorem Priced.actual_link (h : H.Priced d) (ht : H.TrailBound d)
    (hq : q ∈ H.book d) (he : e ∈ H.allowed d M q) : H.Actual d M e := by
  obtain ⟨hs,hl,_⟩ := h.coarse.member _ hq
  obtain ⟨hu,hv,ha,hb,_⟩ := end_info M hl (h.aug_local hq (h.allowed_sub hq _ he)).1
  have h1 := hs _ ha
  have h2 := hs _ hb
  refine ⟨hu,hv,h1,h2,?_⟩
  cases e with
  | access => contradiction
  | table | reserve => exact Rat.le_refl
  | path p => exact ht p (h.path_source hq he) _ _ hu hv h1 h2

theorem Acceptable.realizable {S : Choice I} (hs : H.Acceptable d M S)
    (h : H.Priced d) (ht : H.TrailBound d) : H.realizable d M (H.allChosen d S) := by
  intro i hi
  obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp hi
  exact h.actual_link ht hr (hs.uses _ hr _ he)
end ConstrainedForest.Instance.TrailSystem
