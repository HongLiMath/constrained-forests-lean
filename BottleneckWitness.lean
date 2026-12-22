import PairPacking
/-! A cut between two terminals contains a physical edge of length
at most their Kruskal bottleneck. The initial hierarchy is closed at
the inclusive price of each merger. -/
set_option autoImplicit false
namespace ConstrainedForest
open Planar Kruskal Strata BSet
variable {n : Nat} {P : Mask n} {d u : Table n} {L : Book n} {q : Branch n}
  {x y : Fin n} {D : Group n}

theorem Kruskal.cut_witness (hn : Nonneg P d) (hx : P x = true) (hy : P y = true)
    (X : Mask n) (he : X x ≠ X y) :
    ∃ a b, P a = true ∧ P b = true ∧ X a ≠ X b ∧ d a b ≤ bott P d x y := by
  let t := (allOrdered P).filter (fun e => decide (X e.1 ≠ X e.2))
  have ht : ∀ a b, (a,b) ∈ t ↔ P a = true ∧ P b = true ∧ X a ≠ X b := by
    intro a b
    simp [t,ordered_mem,and_assoc]
  have hh : (x,y) ∈ t := (ht x y).mpr ⟨hx,hy,he⟩
  obtain ⟨⟨a,b⟩,ha⟩ := argmin_exists (w:=fun e => d e.1 e.2) ⟨_,hh⟩
  obtain ⟨he',hm⟩ := argmin_spec ha
  obtain ⟨ha',hb,hc⟩ := (ht a b).mp he'
  refine ⟨a,b,ha',hb,hc,?_⟩
  apply Rat.not_lt.mp
  intro hk
  have hf : Free P d (d a b) X := by
    intro i j hi hj hw
    apply Classical.byContradiction
    intro hu
    exact Rat.not_lt.mpr (hm _ ((ht i j).mpr ⟨hi,hj,hu⟩)) hw
  exact he (((level_free P d _ X).mpr hf) x y
    ((level_iff d hx hy (le_lt (bott_nonneg hn hx hy) hk)).mpr hk))

theorem Kruskal.separated (h : ¬ One P D) :
    ∃ x y, P x = true ∧ P y = true ∧ D.cell x y = false := by
  apply Classical.byContradiction
  intro hh
  apply h
  intro x y hx hy
  cases he : D.cell x y with
  | true => rfl
  | false => exact False.elim (hh ⟨x,y,hx,hy,he⟩)

theorem Strata.top_closed (h : Initial u P L) :
    ∀ q ∈ L, ∀ x y, q.top x = true → P y = true → u x y ≤ q.p → q.top y = true := by
  induction h with
  | leaf => simp
  | @node q f hl hr hs ih =>
    intro r hm x y hx hy he
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hy
    · obtain ⟨C,hc,hc'⟩ := List.mem_flatMap.mp hm
      obtain ⟨hb,hw,ht⟩ := (hs C hc).member _ hc'
      obtain ⟨a,b,ha,hb',hab⟩ := ht.attained hw
      have hp : r.p < q.p := by
        rw [← hab]
        exact hr.strict C hc _ _ (hb _ ha) (hb _ hb')
      exact ih C hc r hc' x y hx
        (hr.closed_child hl hc (hb _ hx) hy (le_lt he hp)) he
end ConstrainedForest
