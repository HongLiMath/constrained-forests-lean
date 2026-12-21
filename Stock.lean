import StripStable
/-! Capacity on the retained strip edges only. Horizontal interface
levels have zero crossing capacity on this subgraph. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet

namespace Instance
variable (I : Instance)
theorem p_le_capacity {x y : I.Point} (h : ∀ e, x e ≤ y e) (U X : I.Cut) :
    I.pCut U x X ≤ I.pCut U y X := by
  apply rs_mono_fin
  intro e
  split
  · exact Rat.mul_le_mul_of_nonneg_right (h e) (ind_nonneg _)
  · exact Rat.le_refl

theorem p_zero_if {x : I.Point} {U X : I.Cut}
    (h : ∀ e, x e ≠ 0 → X (I.left e) = X (I.right e)) :
    I.pCut U x X = 0 := by
  apply rs_eq_zero
  intro e _
  by_cases hx : x e = 0
  · simp [hx]
  · simp [cutBit,h e hx]

namespace Site
variable {I : Instance} (w : I.Site)
def held (e : Fin I.m) :=
  I.inner w.kept e && w.zones.cell (I.left e) (I.right e)
def stock : I.Point := fun e => if w.held e then w.y e else 0
def totalResidual := I.insideSum w.U w.stock w.finish.d
def Rcost (v : I.Vertex) := I.insideSum (w.strip v) w.y w.finish.d
def Icost (v : I.Vertex) := I.internalCost (w.strip v) w.y

theorem held_iff {e : Fin I.m} : w.held e = true ↔
    w.kept (I.left e) = true ∧ w.kept (I.right e) = true ∧
    w.zones.rep (I.left e) = w.zones.rep (I.right e) := by
  simp only [held,inner,Bool.and_eq_true,← w.zones.rep_eq,and_assoc]
theorem stock_mem {e : Fin I.m} (he : w.stock e ≠ 0) : w.held e = true := by
  unfold stock at he
  split at he
  · assumption
  · contradiction
theorem inner_iff {e : Fin I.m} {v : I.Vertex} :
    I.inner (w.strip v) e = true ↔ w.held e = true ∧ w.zones.rep (I.left e) = v := by
  simp only [inner,Bool.and_eq_true,w.strip_iff,w.held_iff]
  grind
theorem held_inner {e : Fin I.m} (he : w.held e = true) : I.inner w.U e = true := by
  obtain ⟨hl,hr,_⟩ := w.held_iff.mp he
  simp [inner,w.kept_sub _ hl,w.kept_sub _ hr]

theorem strip_sum (c : I.Point) :
    rs (List.finRange I.n) (fun v => I.insideSum (w.strip v) w.y c) = I.insideSum w.U w.stock c := by
  unfold insideSum
  rw [rs_swap]
  apply rs_congr
  intro e _
  rw [rs_one (a:=w.zones.rep (I.left e))]
  · by_cases he : w.held e = true
    · rw [if_pos (w.inner_iff.mpr ⟨he,rfl⟩),if_pos (w.held_inner he),stock,if_pos he]
    · rw [if_neg (fun hx => he (w.inner_iff.mp hx).1),stock,if_neg he]
      simp
  · intro v hv
    exact if_neg (fun hx => hv (w.inner_iff.mp hx).2.symm)

theorem residual_total : rs (List.finRange I.n) w.Rcost = w.totalResidual := w.strip_sum _
theorem quiet_horizontal {d : Slice} (hd : d ∈ w.cuts) : I.pCut w.U w.stock (w.high d) = 0 := by
  apply I.p_zero_if
  intro e he
  have hrep := (w.held_iff.mp (w.stock_mem he)).2.2
  exact w.zones_spec.mp (w.zones.rep_eq.mp hrep) d hd

namespace Good
variable {w : I.Site} (h : w.Good)
include h
theorem stock_le (e : Fin I.m) : w.stock e ≤ w.y e := by
  unfold stock
  split
  · exact Rat.le_refl
  · exact h.nonneg _
theorem stock_nonneg (e : Fin I.m) : 0 ≤ w.stock e := by
  unfold stock
  split
  · exact h.nonneg _
  · exact Rat.le_refl
theorem toll_le : I.insideSum w.U w.stock w.toll ≤ w.unspent := by
  apply rs_mono_fin
  intro e
  by_cases he : w.held e = true
  · simp only [stock,if_pos he]; exact Rat.le_refl
  · rw [stock,if_neg he,Rat.zero_mul]
    split
    next hi =>
      by_cases hp : 0 < w.y e
      · have hmem : w.M e = true := by simp [M,internalEdges,cap,support,hi,hp]
        exact Rat.mul_nonneg (h.nonneg _) (h.toll_nonneg hmem)
      · have hz := Rat.le_antisymm (Rat.not_lt.mp hp) (h.nonneg e)
        rw [hz,Rat.zero_mul]
        exact Rat.le_refl
    next => exact Rat.le_refl
end Good
namespace Narrow
variable {w : I.Site} (h : w.Narrow)
include h

theorem quiet_height {s : Rat} (hs : w.allowance ≤ s) :
    I.pCut w.U w.stock (above w.ht s) = 0 := by
  apply I.p_zero_if
  intro e he
  obtain ⟨hl,hr,_⟩ := w.held_iff.mp (w.stock_mem he)
  simp [above,Rat.not_lt.mpr (Rat.le_of_lt (lt_le (h.low hl) hs)),
    Rat.not_lt.mpr (Rat.le_of_lt (lt_le (h.low hr) hs))]

end Narrow
end Site
end Instance
end ConstrainedForest
