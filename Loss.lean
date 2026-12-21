import Level
/-! Simultaneous coarea inequalities in either horizontal orientation,
on a common mesh that also includes every height and any extra levels. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.Site
open BSet
variable {I : Instance} (w : I.Site)

def levels (as : List Rat) :=
  w.diam :: (values w.hor ++ values w.rev ++ values w.ht ++ as)
def ceilLevel (as : List Rat) := topValue (w.levels as)
def samples (as : List Rat) := mesh 0 (w.ceilLevel as) (w.levels as)

variable (as : List Rat)
theorem partition : Part 0 (w.ceilLevel as) (w.levels as) (w.samples as) :=
  mesh_spec (top_spec _).1 _
theorem le_ceil {x : Rat} (hx : x ∈ w.levels as) : x ≤ w.ceilLevel as :=
  (top_spec _).2 _ hx
theorem in_levels {f : I.Coord} (hf : f = w.hor ∨ f = w.rev ∨ f = w.ht) (v : I.Vertex) :
    f v ∈ w.levels as := by
  have hh := mem_values f v
  rcases hf with rfl | rfl | rfl <;> simp [levels,hh]
theorem extra_level {x : Rat} (hx : x ∈ as) : x ∈ w.levels as := by simp [levels,hx]

theorem unspent_eq :
    w.unspent = w.residual -
      (I.insideSum w.U w.y (I.variation w.hor) + I.insideSum w.U w.y (I.variation w.ht)) := by
  unfold unspent toll residual
  rw [I.in_sub,I.in_add]

namespace Good
variable {w : I.Site} (h : w.Good)
include h
theorem samples_ok {f : I.Coord} (hf : f = w.hor ∨ f = w.rev ∨ f = w.ht) (v : I.Vertex) :
    f v ∈ w.levels as ∧ 0 ≤ f v ∧ f v ≤ w.ceilLevel as := by
  have hv := w.in_levels as hf v
  refine ⟨hv,?_,w.le_ceil as hv⟩
  have := h.coordinate_bounds v
  rcases hf with rfl | rfl | rfl <;> grind

theorem area_diam : area (w.samples as) (below w.diam) = w.diam := by
  have hv : w.diam ∈ w.levels as := List.mem_cons_self
  rw [(w.partition as).below_eq _ hv h.diam_nonneg (w.le_ceil as hv)]
  grind

theorem hor_area {f : I.Coord} (hf : f = w.hor ∨ f = w.rev) :
    area (w.samples as) (w.horLoss f) =
      I.insideSum w.U w.y (I.variation w.hor) - w.diam*(w.r/2) := by
  have hk : f = w.hor ∨ f = w.rev ∨ f = w.ht := hf.imp_right Or.inl
  have he := I.coarea_p (w.partition as) w.U w.y f (h.samples_ok as hk)
  have hvar : I.variation f = I.variation w.hor := by
    rcases hf with rfl | rfl
    · rfl
    · exact w.rev_variation
  unfold horLoss p
  rw [area_sub,he,hvar,area_mul,h.area_diam]

theorem ht_area : area (w.samples as) w.htLoss =
    I.insideSum w.U w.y (I.variation w.ht) - w.heightBill := by
  have hv := h.samples_ok as (f:=w.ht) (.inr (.inr rfl))
  unfold htLoss p aPort
  rw [area_sub,I.coarea_p (w.partition as) _ _ _ hv,I.coarea_a (w.partition as) _ _ _ hv]
  rfl

theorem coarea {f : I.Coord} (hf : f = w.hor ∨ f = w.rev) :
    area (w.samples as) (w.horLoss f) + area (w.samples as) w.htLoss + w.unspent ≤ w.slack := by
  rw [h.hor_area as hf,h.ht_area,w.unspent_eq]
  unfold slack
  have hh := h.min_pair
  have he := congrArg (fun a => w.diam*a) (twice_half w.r)
  dsimp only at he
  grind

theorem loss_bounds {f : I.Coord} (hf : f = w.hor ∨ f = w.rev) :
    0 ≤ area (w.samples as) (w.horLoss f) ∧ area (w.samples as) (w.horLoss f) ≤ w.slack ∧
    0 ≤ area (w.samples as) w.htLoss ∧ area (w.samples as) w.htLoss ≤ w.slack := by
  have hl := h.coarea as hf
  have hu := h.unspent_nonneg
  have hp : 0 ≤ area (w.samples as) (w.horLoss f) :=
    (w.partition as).nonneg (fun _ hd => h.hor_loss_nonneg hf (Rat.le_of_lt ((w.partition as).valid _ hd).2.1))
  have hh : 0 ≤ area (w.samples as) w.htLoss :=
    (w.partition as).nonneg (fun _ hd => h.ht_loss_nonneg (Rat.le_of_lt ((w.partition as).valid _ hd).2.1))
  grind

end Good
end ConstrainedForest.Instance.Site
