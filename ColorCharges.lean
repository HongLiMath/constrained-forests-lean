import ColorLedger
/-! The four budgets, measured in physical capacity. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem.Palette
open Paint Kruskal
variable {I : Instance} {β : Type} (A : Palette I β)
    (H : I.TrailSystem) (d : Table I.n) (j : Key I)

def B₃ := rs (H.groups d) (fun j => ind (A.force j && H.retain d j)*H.bGreen d j)
def B₄ := I.copySize*rs H.G (A.damage H d)
theorem B₃_nn : 0 ≤ A.B₃ H d :=
  rs_nonneg (fun _ _ => Rat.mul_nonneg (ind_nonneg _)
    (Rat.mul_nonneg (Rat.le_of_lt I.copy_pos) b_count_nn))
theorem B₄_nn : 0 ≤ A.B₄ H d :=
  Rat.mul_nonneg (Rat.le_of_lt I.copy_pos) (rs_nonneg (fun _ _ => A.damage_nn _ _ _))

theorem forced_eq :
    I.copySize*A.forced H d j = ind (A.force j && H.retain d j)*H.bGreen d j := by
  by_cases hh : A.force j = true ∧ H.retain d j = true
  · have hb : ∀ p, rs (H.tiles d p) (fun q => ind (H.hooked d j p q)) =
        H.borderCount d j p := by
      intro p
      cases he : H.twice d j p <;> simp [hooked,hh.2,he,borderCount]
      rfl
    simp [forced,hh.1,hh.2,hb,bGreen,bCount]
  · cases hf : A.force j <;> cases hr : H.retain d j <;>
      simp [forced,hf,hr,hooked] at hh ⊢

variable [DecidableEq β]
def B₁ := I.copySize*changes (H.exterior d) A.outer
def B₂ := rs (H.groups d) (fun j => I.copySize*changes (H.coreNetwork d j) (A.inner j))
def error := A.B₁ H d + A.B₂ H d + A.B₃ H d + A.B₄ H d

theorem B₁_nn : 0 ≤ A.B₁ H d :=
  Rat.mul_nonneg (Rat.le_of_lt I.copy_pos) (changes_nn _ _)
theorem B₂_nn : 0 ≤ A.B₂ H d :=
  rs_nonneg (fun _ _ => Rat.mul_nonneg (Rat.le_of_lt I.copy_pos) (changes_nn _ _))
theorem error_nn : 0 ≤ A.error H d :=
  Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (A.B₁_nn H d) (A.B₂_nn H d))
    (A.B₃_nn H d)) (A.B₄_nn H d)
theorem tally :
    I.copySize * rs H.G (A.total H d) = A.B₁ H d + A.B₂ H d + A.B₃ H d := by
  rw [A.overall,Rat.mul_add,rs_add,Rat.mul_add,← rs_smul,← rs_smul,← Rat.add_assoc]
  simp only [A.forced_eq,B₁,B₂,B₃]
theorem budget :
    I.copySize*(5*rs H.G (A.total H d) + 3*rs H.G (A.damage H d)) ≤ 5*A.error H d := by
  rw [Rat.mul_add,← Rat.mul_assoc,Rat.mul_comm I.copySize 5,Rat.mul_assoc,
    ← Rat.mul_assoc I.copySize 3,Rat.mul_comm I.copySize 3,Rat.mul_assoc,A.tally]
  exact (show ∀ x y : Rat, 0 ≤ y → 5*x+3*y ≤ 5*(x+y) by intros; grind) _ _ (A.B₄_nn H d)
end ConstrainedForest.Instance.TrailSystem.Palette
