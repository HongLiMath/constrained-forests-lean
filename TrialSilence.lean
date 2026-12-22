import TrialAccept
/-! A successful release is disjoint from all external contacts, even after simultaneous deletions. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (q : Branch I.n)

def SoundDraws (v : Assignment I) := ∀ q ∈ L, (v q).possible H d M q

variable {H d M L q} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {x : Draw I} {xs es : List (Link I)} {P : Position I} {v : Assignment I}
    {m : Branch I.n → Law (Draw I)} {y : I.Point}

theorem more_joins (hj : Joins P (kidGraph P es)) (hs : InSet xs es) :
    Joins P (kidGraph P xs) := by
  apply hj.add_edges
  intro A _ B _ ha
  obtain ⟨hx,hy,hne,i,hi,he,hf⟩ := kid_adj.mp ha
  exact kid_adj.mpr ⟨hx,hy,hne,i,hs _ hi,he,hf⟩

theorem accept_in (hq : q ∈ L) : InSet (H.acceptedLinks d L v) (H.accepted d L q v) :=
  fun _ he => List.mem_flatMap.mpr ⟨_,hq,he⟩

namespace SoundDraws
variable (h : H.SoundDraws d M L v)
include h
theorem silent (hs : H.succeeds d L q v = true) :
    quiet q (v q).free (H.acceptedLinks d L v) = true := by
  have hu := (Bool.and_eq_true _ _ |>.mp hs).2
  apply quiet_iff.mpr
  intro A ha
  apply Bool.eq_false_iff.mpr
  intro hg
  obtain ⟨i,hi,he⟩ := List.any_eq_true.mp hg
  obtain ⟨r,hr,hx⟩ := List.mem_flatMap.mp hi
  have hi' := accepted_sub (h r hr) _ hx
  by_cases hh : r=q
  · subst r
    have hl := (List.mem_filter.mp ((h q hr).1 _ hi')).2
    have hj := Link.entry_unowned (Bool.and_eq_true _ _ |>.mp he).1
    exact Bool.noConfusion (hl.symm.trans hj)
  · have hk := List.all_eq_true.mp hu _ hr
    rw [if_neg hh] at hk
    have hz := quiet_iff.mp (show quiet q (v q).free (v r).full = true from hk) _ ha
    exact Bool.noConfusion (hz.symm.trans (List.any_eq_true.mpr ⟨_,hi',he⟩))

theorem actual (ht : H.TrailBound d) (hl : ∀ q ∈ L, sub q.top H.P ∧ q.Legal) :
    H.realizable d M (H.acceptedLinks d L v) := by
  intro e he
  obtain ⟨r,hr,hx⟩ := List.mem_flatMap.mp he
  exact from_inventory ht (hl _ hr).1 (hl _ hr).2 ((h _ hr).1 _ (accepted_sub (h _ hr) _ hx))
end SoundDraws
end ConstrainedForest.Instance.TrailSystem
