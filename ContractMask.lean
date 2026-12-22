import ExactMargins
/-! Contract a union of occupied classes. Its rank minus one
is precisely the amount of rank that is lost. -/
set_option autoImplicit false
namespace ConstrainedForest
open Planar Kruskal Strata BSet
variable {n : Nat} {P A : Mask n} {B : Group n}

namespace Blocks
def mark (B : Group n) (A : Mask n) (x : Fin n) :=
  if B.onto A (B.rep x) then none else some (B.rep x)
def contractSet (B : Group n) (A : Mask n) := byLabel (B.mark A)

theorem finer_contract (B : Group n) (A : Mask n) : B.refines (B.contractSet A) := by
  intro x y he
  simp only [contractSet,byLabel,mark,B.rep_eq.mpr he,decide_true]

theorem contracted {x y : Fin n} : (B.contractSet A).cell x y = true ↔
    B.mark A x = B.mark A y := by simp [contractSet,byLabel]
end Blocks

namespace ClosedOn
theorem mark_eq (h : ClosedOn P B A) {x : Fin n} (hx : P x = true) :
    B.mark A x = if A x then none else some (B.rep x) := by
  have he : B.onto A (B.rep x) = A x := by
    apply Bool.eq_iff_iff.mpr
    rw [B.onto_iff]
    constructor
    · rintro ⟨y,hy,he⟩
      exact h.2 _ _ hy hx (B.rep_eq.mp he)
    · exact fun ha => ⟨x,ha,rfl⟩
  rw [Blocks.mark,he]

theorem together (h : ClosedOn P B A) {x y : Fin n} (hx : A x = true) (hy : A y = true) :
    (B.contractSet A).cell x y = true := by
  rw [Blocks.contracted,h.mark_eq (h.1 x hx),h.mark_eq (h.1 y hy),hx,hy]
  rfl

theorem isolated (h : ClosedOn P B A) (hl : Live A) : A ∈ (B.contractSet A).slices P := by
  obtain ⟨x,hx⟩ := hl
  refine Blocks.slice_mem.mpr ⟨x,h.1 x hx,ext ?_⟩
  intro y
  rw [Blocks.in_slice]
  constructor
  · rintro ⟨hy,he⟩
    rw [Blocks.contracted,h.mark_eq (h.1 x hx),h.mark_eq hy,hx] at he
    cases ha : A y <;> simp_all only [Bool.false_eq_true,↓reduceIte,reduceCtorEq]
  · exact fun hy => ⟨h.1 _ hy,h.together hx hy⟩

theorem rank_loss (h : ClosedOn P B A) (hl : Live A) :
    B.rank P - (B.contractSet A).rank P = B.rank A - 1 := by
  let D := B.contractSet A
  have hd := D.slice_division P
  have hr := Blocks.rank_subdivide (B.finer_contract A) P
  have he : rs (D.slices P) (fun S => B.rank S - 1) = B.rank A - 1 := by
    rw [rs_single hd.unique (h.isolated hl)]
    intro S hs hn
    obtain ⟨x,hx⟩ := hd.live _ hs
    have hi : ∀ y, S y = true → A y = false :=
      fun y hy => Bool.eq_false_iff.mpr fun ha =>
        hn (hd.separate _ hs _ (h.isolated hl) y hy ha)
    have ho : ∀ y, S y = true → B.cell x y = true := by
      intro y hy
      have hc := Blocks.slice_cell hs hx hy
      change (B.contractSet A).cell x y = true at hc
      rw [Blocks.contracted,h.mark_eq (hd.below _ hs _ hx),h.mark_eq (hd.below _ hs _ hy),
        hi x hx,hi y hy] at hc
      exact B.rep_eq.mp (Option.some.inj hc)
    rw [B.rank_one hx ho]; grind
  have hk : ((D.slices P).length : Rat) = D.rank P := D.quotient_rank P
  change rs (D.slices P) B.rank = B.rank P at hr
  rw [rs_sub,rs_const,Rat.mul_one,hk,hr] at he
  exact he
end ClosedOn
end ConstrainedForest
