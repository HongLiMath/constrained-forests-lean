import FourPassage
/-! Directed coarea counts only a loss of reachability in the prescribed direction. -/
set_option autoImplicit false
namespace ConstrainedForest.FourWay
open Paint
variable {α : Type} {R : Leg α → Prop} {x y z : α} {es : List (Leg α)} {b c : Bool}

def dip (u v s : Rat) := dropBit (decide (u≤s)) (decide (v≤s))

theorem dip_measure {a b x y d : Rat} {xs : List Rat} {ds : Mesh} (h : Part a b xs ds)
    (hab : a≤b) (hx : x ∈ xs) (hy : y ∈ xs) (hd : 0≤d) (he : y≤x+d) :
    area ds (dip x y) ≤ d := by
  by_cases hu : y≤x
  · have hz : dip x y=(fun _ => 0) := by
      funext s
      by_cases hs : x≤s
      · simp [dip,dropBit,Rat.le_trans hu hs]
      simp [dip,dropBit,hs]
    rw [hz,area_const,Rat.mul_zero]
    exact hd
  have hh : dip x y=(fun s => ind (over x y s)) := by
    funext s
    by_cases hs : x≤s
    · have hn := Rat.not_lt.mpr hs
      by_cases ht : y≤s
      · simp [dip,dropBit,over,hn,Rat.not_lt.mpr ht,ht]
      simp [dip,dropBit,over,hn,Rat.not_le.mp ht,hs,ht]
    have ht : ¬y≤s := fun h' => hu (Rat.le_trans h' (Rat.le_of_lt (Rat.not_le.mp hs)))
    simp [dip,dropBit,over,Rat.not_le.mp hs,Rat.not_le.mp ht,hs]
  rw [hh,h.band_measure hab hx hy]
  exact variation_le hab (by grind) (by grind) hd

structure Levels (α : Type) where
  left : α → Bool → Rat
  right : α → Bool → Rat

namespace Levels
variable (V : Levels α)
def read (t : Rat) (x : α) : Types where
  left := fun b => decide (V.left x b ≤ t)
  right := fun b => decide (V.right x b ≤ t)
def valuesAt (x : α) := [V.left x false,V.left x true,V.right x false,V.right x true]
def splits (es : List (Leg α)) := es.flatMap fun e => V.valuesAt e.x ++ V.valuesAt e.y
def fee (es : List (Leg α)) (t : Rat) := rs es (faults (V.read t))
def choose (es : List (Leg α)) (r : Rat) := bestSample (mesh 0 r (V.splits es)) (V.fee es)
theorem reading {e : Leg α} (he : e ∈ es) (b : Bool) :
    V.left e.x b ∈ V.splits es ∧ V.left e.y b ∈ V.splits es ∧
    V.right e.x b ∈ V.splits es ∧ V.right e.y b ∈ V.splits es := by
  have hh : ∀ v ∈ V.valuesAt e.x ++ V.valuesAt e.y, v ∈ V.splits es :=
    fun _ hv => List.mem_flatMap.mpr ⟨e,he,hv⟩
  exact ⟨hh _ (by cases b <;> simp [valuesAt]),hh _ (by cases b <;> simp [valuesAt]),
    hh _ (by cases b <;> simp [valuesAt]),hh _ (by cases b <;> simp [valuesAt])⟩
end Levels
end ConstrainedForest.FourWay
