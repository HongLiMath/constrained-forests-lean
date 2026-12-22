import TreeShores
/-! Recognize width-one and width-two cuts by labeled fundamental splits. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

open Circular

theorem one_edge (hx : width T X=1) : ∃ e, Bridge T e X := by
  obtain ⟨e,he⟩ := List.length_eq_one_iff.mp hx
  obtain ⟨ht,hv⟩ := List.mem_filter.mp (show e ∈ T.filter (straddles X) by simp [he])
  exact ⟨e,Tree.occurs ht (straddles_eq.mp hv) hx⟩

structure TwoEdges (T : Graph α) (X : BSet α) (e f : Edge α) : Prop where
  fst : e ∈ T
  snd : f ∈ T
  distinct : e ≠ f
  exactly : ∀ i ∈ T, X i.1 ≠ X i.2 ↔ i=e ∨ i=f

theorem two_edges (hd : T.Nodup) (hx : width T X=2) : ∃ e f, TwoEdges T X e f := by
  have he : ∃ e f, T.filter (straddles X)=[e,f] := by
    unfold width at hx
    revert hx
    generalize T.filter (straddles X) = L
    intro hx
    cases L with
    | nil => contradiction
    | cons e s =>
      obtain ⟨f,hf⟩ := List.length_eq_one_iff.mp (show s.length=1 by simp_all)
      exact ⟨e,f,by rw [hf]⟩
  obtain ⟨e,f,he⟩ := he
  have hh := hd.filter (straddles X)
  rw [he] at hh
  refine ⟨e,f,(List.mem_filter.mp (show e ∈ T.filter (straddles X) by simp [he])).1,
    (List.mem_filter.mp (show f ∈ T.filter (straddles X) by simp [he])).1,by simpa using hh,?_⟩
  intro i hi
  have hm : i ∈ T.filter (straddles X) ↔ X i.1 ≠ X i.2 := by simp [hi,straddles]
  rw [← hm,he];simp

theorem TwoEdges.symm (h : TwoEdges T X e f) : TwoEdges T X f e :=
  ⟨h.snd,h.fst,Ne.symm h.distinct,fun _ hi => (h.exactly _ hi).trans or_comm⟩

theorem TwoEdges.falls (h : TwoEdges T X e f) : X e.1 ≠ X e.2 :=
  (h.exactly e h.fst).mpr (.inl rfl)

theorem TwoEdges.rep [DecidableEq α] (h : TwoEdges T X e f) (ht : Tree V T) :
    Concordant V X (mixCut (shore V T e) (shore V T f)) := by
  apply ht.connected.agree
  intro i hi
  rw [straddles_mix]
  apply Bool.eq_iff_iff.mpr
  have he := ht.shore_cross h.fst hi
  have hf := ht.shore_cross h.snd hi
  rw [straddles_eq,h.exactly _ hi]
  have := h.distinct
  grind

theorem TwoEdges.switch (h : TwoEdges T X e f) (ha : Bridge T e Y) :
    Bridge T f (mixCut X Y) := by
  refine ⟨h.snd,?_,?_⟩
  · rw [← straddles_eq,straddles_mix,straddles_eq.mpr h.symm.falls]
    simp [straddles,ha.others _ h.snd (Ne.symm h.distinct)]
  · intro i hi hn
    exact (parity_eq _ _ _ _).mpr (by rw [h.exactly _ hi,ha.only hi];simp [hn])
end ConstrainedForest.FG
