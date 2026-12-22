import GraphDegree
/-! Locate the first edge toward a target using its fundamental cut.
At a degree-two vertex the two incident cuts separate it from every
other vertex. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V : List α} {T : Graph α} {X : BSet α}
    {e : Edge α} {v u a b : α}

theorem spike_cross (v : α) (he : e.1 ≠ e.2) :
    decide (e.1=v) ≠ decide (e.2=v) ↔ hit v e = true := by
  rw [hit_iff]
  by_cases hv : e.1=v
  · rw [← hv]; simp [Ne.symm he]
  by_cases hu : e.2=v
  · rw [← hu]; simp [he]
  simp [hv,hu,Ne.symm hv,Ne.symm hu]

theorem Bridge.opposite_side (h : Bridge T e X) (he : hit v e = true) :
    X v ≠ X (opposite v e) := by
  have hx := h.crosses
  rcases hit_order he with h1|h1 <;> rw [← h1] at hx
  · exact hx
  · exact Ne.symm hx

theorem bool_third {a b c : Bool} (h : a ≠ b) (k : a ≠ c) : b=c := by
  cases a <;> cases b <;> cases c <;> grind

namespace Tree
variable (t : Tree V T)
include t
theorem toward (hv : v ∈ V) (hu : u ∈ V) (hne : v ≠ u) (hd : degree T v = 2) :
    ∃ e X, Bridge T e X ∧ hit v e = true ∧ X v ≠ X u := by
  obtain ⟨i,j,hi,hj,hn,hh⟩ := t.two_edges hd
  obtain ⟨X,hx⟩ := t.bridge hi
  obtain ⟨Y,hy⟩ := t.bridge hj
  by_cases hp : X v ≠ X u
  · exact ⟨i,X,hx,(hh i hi).mpr (.inl rfl),hp⟩
  by_cases hq : Y v ≠ Y u
  · exact ⟨j,Y,hy,(hh j hj).mpr (.inr rfl),hq⟩
  have hs : Stable T (fun w => (X w != Y w) != decide (w=v)) := by
    intro e he
    apply (parity_eq _ _ _ _).mpr
    rw [spike_cross _ (t.nonloop he),hh _ he]
    by_cases hi' : e=i
    · subst e
      have ho := hy.others _ hi hn
      have hc := hx.crosses
      simp [ho,hc]
    by_cases hj' : e=j
    · subst e
      have ho := hx.others _ hj (Ne.symm hn)
      have hc := hy.crosses
      simp [ho,hc]
    rw [hx.others e he hi',hy.others e he hj']
    simp [hi',hj']
  have ht := t.connected _ hs v hv u hu
  simp [Ne.symm hne,Classical.not_not.mp hp,Classical.not_not.mp hq] at ht

theorem forward (hx : Bridge T e X) (he : hit v e = true) (hvu : X v ≠ X u)
    (hu : u ∈ V) (hne : opposite v e ≠ u) (hd : degree T (opposite v e) = 2) :
    ∃ f Y, Bridge T f Y ∧ hit (opposite v e) f = true ∧ Y v ≠ Y u ∧
      f ≠ e ∧ opposite (opposite v e) f ≠ v := by
  have ha := (adj_of_hit hx.edge he).vertices t.support
  obtain ⟨f,Y,hy,hf,hau⟩ := t.toward ha.2 hu hne hd
  have hfe : f ≠ e := by
    rintro rfl
    have hh := (hy.agree hx t.connected ha.2 hu).mp hau
    exact hh (bool_third (hx.opposite_side he) hvu)
  have hy' : Y v = Y (opposite v e) := by
    have ho := hy.others _ hx.edge (Ne.symm hfe)
    rcases hit_order he with h1|h1 <;> rw [← h1] at ho
    · exact ho
    · exact ho.symm
  exact ⟨f,Y,hy,hf,by rw [hy']; exact hau,hfe,
    fun hh => (hy.opposite_side hf) (by rw [hh,hy'])⟩
end Tree
end ConstrainedForest.FG
