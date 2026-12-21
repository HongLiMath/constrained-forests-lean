import Narrow
/-! Search for a low height cut on the finite mesh. Processing only
positive-width slices also covers a collapsed horizontal axis. -/
set_option autoImplicit false
namespace ConstrainedForest

theorem le_lt {a b c : Rat} (h : a ≤ b) (k : b < c) : a < c := by grind
theorem lt_le {a b c : Rat} (h : a < b) (k : b ≤ c) : a < c := by grind
theorem lt_lt {a b c : Rat} (h : a < b) (k : b < c) : a < c := by grind

theorem band_point {lo hi l s f : Rat} (hl : 0 < l) (hf : 0 ≤ f)
    (h : lo < s → s < hi → l < f) (hn : s ≠ lo) :
    l*below hi s ≤ f + l*below lo s := by
  unfold below
  by_cases hq : s < lo
  · by_cases hp : s < hi <;> simp [hp,hq] <;> grind
  · have h0 := Rat.lt_of_le_of_ne (Rat.not_lt.mp hq) (Ne.symm hn)
    by_cases hp : s < hi <;> simp [hp,hq] <;> grind

theorem Part.find_band {b lo hi l : Rat} {xs : List Rat} {ds : Mesh} {f : Rat → Rat}
    (p : Part 0 b xs ds) (hl : 0 < l) (hf : ∀ d ∈ ds, 0 ≤ f d.x)
    (hx : lo ∈ xs) (hy : hi ∈ xs) (hlo : 0 ≤ lo) (hhi : lo ≤ hi) (hb : hi ≤ b)
    (hcost : area ds f + l*lo < l*hi) :
    ∃ d ∈ ds, lo < d.x ∧ d.x < hi ∧ f d.x ≤ l := by
  apply Classical.byContradiction
  intro hn
  have hle : area ds (fun s => l*below hi s) ≤
      area ds (fun s => f s+l*below lo s) := by
    apply p.mono
    intro d hd
    apply band_point hl (hf _ hd)
    · intro ha hc
      have hx' : ¬ f d.x ≤ l := fun h => hn ⟨d,hd,ha,hc,h⟩
      grind
    · intro he
      exact p.avoids _ hd (he.symm ▸ hx)
  rw [area_smul,area_add,area_smul,p.below_eq _ hx hlo (Rat.le_trans hhi hb),
    p.below_eq _ hy (Rat.le_trans hlo hhi) hb] at hle
  grind

namespace Instance.Site
open BSet
variable {I : Instance} (w : I.Site)
def offsets := [w.allowance,300*w.slack]
def grid := w.samples w.offsets
def suitable (d : Slice) := decide (300*w.slack < d.x) && decide (d.x < w.allowance) &&
  decide (w.htLoss d.x ≤ lambdaCF)
def ceiling := ((w.grid.find? w.suitable).getD ⟨0,0⟩).x
def roof := above w.ht w.ceiling
def kept := diff w.U w.roof

theorem grid_part : Part 0 (w.ceilLevel w.offsets) (w.levels w.offsets) w.grid :=
  w.partition w.offsets
theorem allowance_in : w.allowance ∈ w.levels w.offsets := w.extra_level _ (by simp [offsets])
theorem height_in : 300*w.slack ∈ w.levels w.offsets := w.extra_level _ (by simp [offsets])
theorem kept_sub : sub w.kept w.U := by
  intro v hv; exact ((Bool.and_eq_true _ _).mp hv).1

namespace Narrow
variable {w : I.Site} (h : w.Narrow)
include h

theorem ceiling_spec :
    300*w.slack < w.ceiling ∧ w.ceiling < w.allowance ∧ w.htLoss w.ceiling ≤ lambdaCF := by
  have h0 : 0 ≤ 300*w.slack :=
    Rat.mul_nonneg (by decide +kernel) h.toGood.slack_nonneg
  have hl : area w.grid w.htLoss ≤ w.slack :=
    (h.toGood.loss_bounds w.offsets (f:=w.hor) (.inl rfl)).2.2.2
  have hh := le_lt (Rat.add_le_add_right.mpr hl) h.bounds.2.2.2
  obtain ⟨d,hd,d1,d2,d3⟩ := w.grid_part.find_band lambda_pos
    (fun _ he => h.toGood.ht_loss_nonneg (Rat.le_of_lt (w.grid_part.valid _ he).2.1))
    w.height_in w.allowance_in h0 (Rat.le_of_lt h.bounds.2.1) (w.le_ceil _ w.allowance_in) hh
  unfold ceiling
  cases he : w.grid.find? w.suitable with
  | none =>
    have hv : w.suitable d = true := by simp [suitable,d1,d2,d3]
    exact False.elim (List.find?_eq_none.mp he _ hd hv)
  | some e =>
    have := List.find?_some he
    simp only [suitable,Bool.and_eq_true,decide_eq_true_eq] at this
    exact ⟨this.1.1,this.1.2,this.2⟩

theorem retained : sub w.P w.kept := by
  intro v hv
  have hu := w.terminal_mem hv
  have hh := le_lt (h.toGood.height hv) h.ceiling_spec.1
  have hn : ¬w.ceiling < w.ht v := by grind
  simp [kept,diff,roof,above,hu,hn]

theorem low {v : I.Vertex} (hv : w.kept v = true) : w.ht v < w.allowance := by
  simp [kept,diff,roof,above] at hv
  exact le_lt (by grind : w.ht v ≤ w.ceiling) h.ceiling_spec.2.1

theorem new_exterior : I.capY w.y w.kept ≤ w.r+lambdaCF := by
  have h0 : w.p w.roof - w.aPort w.roof ≤ lambdaCF := h.ceiling_spec.2.2
  rw [kept,I.other_partition,I.capY_boundary]
  unfold p aPort at h0
  unfold r
  exact (show ∀ p a b l : Rat, p-a ≤ l → p+b-a ≤ b+l by intros; grind) _ _ _ _ h0

end Narrow
end Instance.Site
end ConstrainedForest
