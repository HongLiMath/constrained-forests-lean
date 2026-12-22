import UniformCore
/-! Exact cut arithmetic for two disjoint blocks and the three-part test. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet Paint Kruskal Off
variable {α : Type}
def joins (U V : BSet α) (x y : α) := (U x && V y) || (V x && U y)
theorem joins_comm (U V : BSet α) (x y : α) : joins U V x y = joins V U x y := Bool.or_comm _ _
theorem joins_symm (U V : BSet α) (x y : α) : joins U V x y = joins U V y x := by
  rw [joins,joins,Bool.and_comm (U x),Bool.and_comm (V x),Bool.or_comm]
theorem join_bits {U V : BSet α} (h : disj U V) (x y : α) :
    ind (U x != U y) + ind (V x != V y) = ind (cup U V x != cup U V y) +
      2*ind (joins U V x y) := by
  have hx := h x
  have hy := h y
  unfold cup joins
  cases ha : U x <;> cases hb : U y <;> cases hc : V x <;> cases hd : V y <;>
    first | decide +kernel | grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
def shared (U V : I.Cut) := evaluate (H.market d M)
  (fun a b => ind (joins (up U) (up V) a b))
theorem shared_symm (U V : I.Cut) : H.shared d M U V = H.shared d M V U := by
  unfold shared evaluate
  apply rs_congr
  intro e _
  dsimp only
  rw [joins_comm]

variable {H d M} {U V : I.Cut} {X : Fin 2 → I.Cut}
theorem up_disj (h : disj U V) : disj (up U) (up V) := by
  rintro (_|u) hu
  · contradiction
  · exact h u hu
theorem bar_pair (h : disj U V) :
    H.bar d M U + H.bar d M V = H.bar d M (cup U V) + 2*H.shared d M U V := by
  rw [← market_cut,← market_cut,← market_cut,shared,← eval_add,← eval_mul,← eval_add]
  apply rs_congr
  intro e _
  dsimp only
  rw [join_bits (up_disj h),up_cup,up_cup]
  rfl

theorem Marking.disjoint (hx : H.Marking d M X) : disj (X 0) (X 1) := by
  intro a ha
  exact Bool.eq_false_iff.mpr (fun h => (by decide : (0:Fin 2) ≠ 1) (hx.apart _ _ a ha h))

theorem Marking.three_total (hx : H.Marking d M X) :
    H.onColors d M X ink =
    H.bar d M (X 0) + H.bar d M (X 1) - H.shared d M (X 0) (X 1) := by
  exact (show ∀ a b c t z : Rat, 2*z=a+b+c → a+b=c+2*t → z=a+b-t by
    intros; grind) _ _ _ _ _ hx.third (bar_pair hx.disjoint)

theorem sum_finTwo (f : Fin 2 → Rat) : rs (List.finRange 2) f = f 0 + f 1 := by
  rw [show List.finRange 2 = [0,1] by decide +kernel,rs_cons,rs_cons,rs_nil,Rat.add_zero]
theorem surplus_two (X : Fin 2 → I.Cut) :
    H.surpluses d M X = H.bar d M (X 0)-2 + (H.bar d M (X 1)-2) := sum_finTwo _
end Instance.TrailSystem
end ConstrainedForest
