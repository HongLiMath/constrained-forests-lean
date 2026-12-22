import LocalForest
/-! A preorder hierarchy never revisits a top. Later links either
remain inside a given top or avoid it completely. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Off
variable {n : Nat} {B A C : Mask n} {L : Book n} {q r : Branch n}
    {tip : Mask n → Prop} {rule : Branch n → Prop}
def Earlier (q r : Branch n) :=
  q.top ≠ r.top ∧ (sub r.top q.top ∨ disj q.top r.top)

theorem Branch.Legal.above (hl : q.Legal) (ha : A ∈ q.kids) (hs : sub r.top A) :
    Earlier q r := by
  refine ⟨?_,.inl (sub_trans hs (hl.below _ ha))⟩
  obtain ⟨D,hd,hn⟩ := hl.other hl.many ha
  obtain ⟨x,hx⟩ := hl.live _ hd
  intro he
  have hv := hl.below _ hd x hx
  rw [he] at hv
  exact Bool.noConfusion ((hl.disjoint hd ha hn x hx).symm.trans (hs x hv))

theorem earlier_disjoint (hl : q.Legal) (hd : disj A C)
    (hs : sub q.top A) (ht : sub r.top C) : Earlier q r := by
  have he : disj q.top r.top := fun x hx => Bool.eq_false_iff.mpr fun hy =>
    Bool.noConfusion ((hd x (hs _ hx)).symm.trans (ht _ hy))
  refine ⟨?_,.inr he⟩
  obtain ⟨x,hx⟩ := hl.nonempty
  intro hh
  exact Bool.noConfusion ((he x hx).symm.trans (show r.top x = true from by rw [← hh]; exact hx))

theorem Layout.preorder (h : Layout tip rule B L) : L.Pairwise Earlier := by
  induction h with
  | leaf => exact List.Pairwise.nil
  | @node q f hq _ hs ih =>
    rw [List.pairwise_cons,List.pairwise_flatMap]
    refine ⟨?_,ih,?_⟩
    · intro r hr
      obtain ⟨A,ha,hm⟩ := List.mem_flatMap.mp hr
      exact hq.above ha ((hs A ha).member _ hm).1
    · apply List.Pairwise.imp_of_mem _ hq.unique
      intro A C ha hc hn r hr s ht
      have h1 := (hs A ha).member _ hr
      exact earlier_disjoint h1.2.1 (hq.disjoint ha hc hn) h1.1 ((hs C hc).member _ ht).1

theorem Layout.distinct_tops (h : Layout tip rule B L) : (L.map Branch.top).Nodup :=
  List.pairwise_map.mpr (h.preorder.imp fun hh => hh.1)

theorem Layout.unique (h : Layout tip rule B L) : L.Nodup :=
  nodup_of_projection h.distinct_tops
end ConstrainedForest.Strata
