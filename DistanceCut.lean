import Proximity
/-! Lower bounds on all separating cuts imply connectivity and a
residual distance bound by coarea inside an induced subgraph. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

def fromVertex (M : I.Edges) (c : I.Point) (a : I.Vertex) : I.Coord :=
  fun x => if (I.components M).cell a x then I.dist M c a x else 0

theorem from_step {M : I.Edges} {c : I.Point} (hc : ∀ e, M e = true → 0 ≤ c e)
    (a : I.Vertex) {e : Fin I.m} (he : M e = true) :
    I.variation (I.fromVertex M c a) e ≤ c e := by
  have hs := (I.components M).stable_cell a _ _ (I.edge_connected he)
  unfold variation fromVertex
  rw [← hs]
  split
  next hl => exact gap_le.mpr (I.dist_diff hc he hl)
  next => rw [gap_diag]; exact hc e he

theorem from_nonneg {M : I.Edges} {c : I.Point} (hc : ∀ e, M e = true → 0 ≤ c e)
    (a x : I.Vertex) : 0 ≤ I.fromVertex M c a x := by
  unfold fromVertex
  split
  · exact I.dist_pos_or_zero hc _ _
  · exact Rat.le_refl

theorem p_zero_misses {U X : I.Cut} {y : I.Point} (hy : ∀ e, 0 ≤ y e)
    (h : I.misses (I.internalEdges U y) X) : I.pCut U y X = 0 := by
  apply rs_eq_zero
  intro e _
  split
  next he =>
    by_cases hp : 0 < y e
    · have hx := h e (by simp [internalEdges,cap,he,support,hp])
      simp [cutBit,hx]
    · rw [Rat.le_antisymm (Rat.not_lt.mp hp) (hy e),Rat.zero_mul]
  next => rfl

theorem p_connects {U : I.Cut} {y : I.Point} {a b : I.Vertex}
    (hy : ∀ e, 0 ≤ y e) (h : ∀ X : I.Cut, X b = true → X a = false → 0 < I.pCut U y X) :
    I.Links (I.internalEdges U y) a b := by
  let B := I.components (I.internalEdges U y)
  cases he : B.cell b a with
  | true => exact B.symm he
  | false =>
    have hp := h _ (B.refl b) he
    have hm : I.misses (I.internalEdges U y) (B.cell b) :=
      (I.components_spec _ _).mp (B.stable_cell b)
    rw [I.p_zero_misses hy hm] at hp
    exact False.elim (Rat.not_lt.mpr Rat.le_refl hp)

theorem capacity_distance {U : I.Cut} {y c : I.Point} {a b : I.Vertex} {k : Rat}
    (hy : ∀ e, 0 ≤ y e) (hc : ∀ e, I.internalEdges U y e = true → 0 ≤ c e)
    (hk : 0 < k) (h : ∀ X : I.Cut, X b = true → X a = false → k ≤ I.pCut U y X) :
    I.Links (I.internalEdges U y) a b ∧
    I.dist (I.internalEdges U y) c a b * k ≤ I.insideSum U y c := by
  have hl := I.p_connects hy (a:=a) (b:=b) (fun X hb ha => lt_le hk (h X hb ha))
  refine ⟨hl,?_⟩
  let M := I.internalEdges U y
  let f := I.fromVertex M c a
  let xs := values f
  let ds := mesh 0 (topValue xs) xs
  have part : Part 0 (topValue xs) xs ds := mesh_spec (top_spec xs).1 _
  have hv : ∀ v, f v ∈ xs ∧ 0 ≤ f v ∧ f v ≤ topValue xs :=
    fun v => ⟨mem_values _ _,I.from_nonneg hc a v,(top_spec _).2 _ (mem_values _ _)⟩
  have ha : f a = 0 := by simp [f,fromVertex,(I.components M).refl,I.dist_self hc,M]
  have hb : f b = I.dist M c a b := if_pos hl
  have he : area ds (below (f b)) = I.dist M c a b := by
    rw [part.below_eq _ (hv b).1 (hv b).2.1 (hv b).2.2,hb]
    grind
  have hstep := I.inside_mono (U:=U) (f:=I.variation f) hy (fun _ he => I.from_step hc a he)
  apply Rat.le_trans _ hstep
  rw [← I.coarea_p part _ _ _ hv,← he,← area_mul]
  apply part.mono
  intro d hd
  by_cases hh : d.x < f b
  · rw [below,decide_eq_true hh,ind_true,Rat.one_mul]
    have hx := (part.valid _ hd).2.1
    exact h _ (decide_eq_true hh) (by simp [above,ha]; grind)
  · rw [below,decide_eq_false hh,ind_false,Rat.zero_mul]
    exact I.p_nonneg hy _ _
end ConstrainedForest.Instance
