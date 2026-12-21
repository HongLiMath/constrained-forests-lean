import Blocks
import Sums
/-! Connectivity from a sequence of explicit component mergers. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet
namespace Blocks
variable {α : Type} (C : Blocks α)

def touch (a b : α) : BSet α := cup (C.cell a) (C.cell b)

theorem stable_touch (a b : α) : C.stable (C.touch a b) := by
  intro x y h
  unfold touch cup
  rw [C.stable_cell a x y h,C.stable_cell b x y h]

def join (a b : α) : Blocks α where
  cell x y := C.cell x y || (C.touch a b x && C.touch a b y)
  refl := by intro v; simp [C.refl]
  congr := by
    intro v w h
    funext u
    simp only [Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h | ⟨hv,hw⟩
    · rw [C.congr v w h,C.stable_touch a b v w h]
    · have h1 : C.cell v u = true → C.touch a b u = true :=
        fun he => (C.stable_touch a b v u he).symm.trans hv
      have h2 : C.cell w u = true → C.touch a b u = true :=
        fun he => (C.stable_touch a b w u he).symm.trans hw
      rw [hv,hw]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true,Bool.and_eq_true]
      grind

theorem refines_join (a b : α) : C.refines (C.join a b) := by
  intro x y h
  simp [join,h]

theorem joined (a b : α) : (C.join a b).cell a b = true := by
  simp [join,touch,cup,C.refl]

theorem stable_join (a b : α) (S : BSet α) :
    (C.join a b).stable S ↔ C.stable S ∧ S a = S b := by
  constructor
  · intro h
    exact ⟨C.mono (C.refines_join a b) h,h a b (C.joined a b)⟩
  · rintro ⟨h,he⟩ x y hxy
    have hval : ∀ u, C.touch a b u = true → S a = S u := by
      intro u hu
      rcases Bool.or_eq_true _ _ |>.mp hu with ha | hb
      · exact h a u ha
      · exact he.trans (h b u hb)
    simp only [join,Bool.or_eq_true,Bool.and_eq_true] at hxy
    rcases hxy with hxy | ⟨hx,hy⟩
    · exact h x y hxy
    · exact (hval x hx).symm.trans (hval y hy)

theorem merge_cells (a b : α) :
    (C.join a b).cell a = cup (C.cell a) (C.cell b) := by
  funext x
  simp [join,touch,cup,C.refl]

theorem stable_refines {D : Blocks α} :
    C.refines D ↔ ∀ S, D.stable S → C.stable S := by
  constructor
  · exact fun h _ => C.mono h
  · intro h v w hw
    have he := h (D.cell v) (D.stable_cell v) v w hw
    exact he.symm.trans (D.refl v)

theorem identity_stable [DecidableEq α] (S : BSet α) :
    (Blocks.byLabel (id : α → α)).stable S := by
  intro v w h
  simp [byLabel] at h
  rw [h]

end Blocks
namespace Instance
variable (I : Instance)

def build (C : Blocks (Fin I.n)) : List (Fin I.m) → Blocks (Fin I.n)
  | [] => C
  | e :: es => (build C es).join (I.left e) (I.right e)

theorem build_spec (C : Blocks (Fin I.n)) (es : List (Fin I.m)) (S : I.Cut) :
    (I.build C es).stable S ↔ C.stable S ∧ ∀ e ∈ es, S (I.left e) = S (I.right e) := by
  induction es with
  | nil => simp [build]
  | cons e es ih =>
    rw [build,Blocks.stable_join,ih]
    simp only [List.mem_cons]
    grind

def components (F : I.Edges) : Blocks (Fin I.n) :=
  I.build (Blocks.byLabel id) ((List.finRange I.m).filter F)

def misses (F : I.Edges) (S : I.Cut) : Prop :=
  ∀ e, F e = true → S (I.left e) = S (I.right e)

theorem components_spec (F : I.Edges) (S : I.Cut) :
    (I.components F).stable S ↔ I.misses F S := by
  rw [components,build_spec]
  constructor
  · rintro ⟨_,h⟩ e he
    exact h e (List.mem_filter.mpr ⟨mem_all e,he⟩)
  · intro h
    exact ⟨Blocks.identity_stable S,fun e he => h e (List.mem_filter.mp he).2⟩

theorem components_mono {F H : I.Edges} (h : sub F H) :
    (I.components F).refines (I.components H) := by
  apply (I.components F).stable_refines.mpr
  intro S hs
  exact (I.components_spec F S).mpr (fun e he => (I.components_spec H S).mp hs e (h e he))

theorem edge_connected {F : I.Edges} {e : Fin I.m} (he : F e = true) :
    (I.components F).cell (I.left e) (I.right e) = true := by
  let A := I.components F
  have hs := (I.components_spec F _).mp (A.stable_cell (I.left e)) e he
  exact hs.symm.trans (A.refl _)

theorem feasible_cuts (F : I.Edges) :
    I.feasible F ↔ ∀ S, I.misses F S → I.f S = false := by
  constructor
  · intro h S hs
    cases hn : I.f S with
    | false => rfl
    | true =>
      obtain ⟨e,he,hc⟩ := h S hn
      exact False.elim (hc (hs e he))
  · intro h S hn
    apply Classical.byContradiction
    intro hh
    have hm : I.misses F S := by
      intro e he
      apply Classical.byContradiction
      exact fun hc => hh ⟨e,he,hc⟩
    have := h S hm
    grind

theorem feasible_components (F : I.Edges) :
    I.feasible F ↔ ∀ v, I.f ((I.components F).cell v) = false := by
  rw [I.feasible_cuts]
  constructor
  · exact fun h v => h _ ((I.components_spec F _).mp ((I.components F).stable_cell v))
  · intro h S hm
    exact (I.components F).zero_of_classes I.proper (List.finRange I.n) S
      ((I.components_spec F S).mpr hm) (fun v _ => mem_all v) (fun v _ => h v)

def test (F : I.Edges) : Bool :=
  (List.finRange I.n).all (fun v => !(I.f ((I.components F).cell v)))

theorem test_spec (F : I.Edges) : I.test F = true ↔ I.feasible F := by
  rw [I.feasible_components,test,List.all_eq_true]
  simp [mem_all]

theorem test_infeasible :
    I.test all = false ↔ ¬ ∃ F, I.feasible F := by
  rw [I.feasible_iff_full,← I.test_spec]
  change I.test all = false ↔ ¬I.test all = true
  cases I.test all <;> simp

theorem feasible_mono {F H : I.Edges} (h : sub F H) (hf : I.feasible F) :
    I.feasible H := by
  intro S hs
  obtain ⟨e,he,hc⟩ := hf S hs
  exact ⟨e,h e he,hc⟩

theorem empty_feasible (h : ∀ v, Proper.terminal I.f v = false) : I.feasible nil := by
  intro S hs
  obtain ⟨v,_,ht⟩ := I.proper.has_terminal hs
  have := h v
  grind

theorem merge_feasible {F H : I.Edges} (h : (I.components F).refines (I.components H))
    (hf : I.feasible F) : I.feasible H :=
  (I.feasible_components H).mpr (Blocks.coarsen_zero _ _ h I.proper
    ((I.feasible_components F).mp hf))

theorem cost_sum (F : I.Edges) :
    I.cost F = rs (List.finRange I.m) (fun e => ind (F e)*I.price e) := by
  change rs (List.finRange I.m) _ = _
  apply rs_congr
  intro e _
  cases he : F e <;> simp

theorem cost_mono {F H : I.Edges} (h : sub F H) : I.cost F ≤ I.cost H := by
  rw [I.cost_sum,I.cost_sum]
  apply rs_mono
  intro e _
  exact Rat.mul_le_mul_of_nonneg_right (ind_mono (h e)) (I.nonneg e)

theorem cost_union (F H : I.Edges) : I.cost (cup F H) ≤ I.cost F + I.cost H := by
  rw [I.cost_sum,I.cost_sum,I.cost_sum,← rs_add]
  apply rs_mono
  intro e _
  have hp := I.nonneg e
  cases h1 : F e <;> cases h2 : H e <;> simp [cup,h1,h2] <;> grind

end Instance
end ConstrainedForest
