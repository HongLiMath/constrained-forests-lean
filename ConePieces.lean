import PieceOrder
import ActualBands
/-! Six lines suffice for the core coordinate on any copy and
for comparison with the lower boundary of its threshold band. -/
set_option autoImplicit false
namespace ConstrainedForest.Piecewise
open Kruskal
def rising (a : Rat) : Line := ⟨1,a⟩
def falling (b : Rat) : Line := ⟨-1,b⟩
def coneLines (L a b x y s : Rat) :=
  [rising a,falling (L+b),falling (ceilingBand s-x),rising (ceilingBand s-(L+y)),
    Line.flat (ceilingBand s),Line.flat s]

def coordinate (L a b x y s : Rat) (own : Bool) (t : Rat) :=
  least (along L t a b) (ceilingBand s - (if own then 0 else along L t x y))

theorem rise_val (a t : Rat) : (rising a).val t = t+a := by
  simp [rising,Line.val]
theorem fall_val (b t : Rat) : (falling b).val t = b-t := by
  unfold falling Line.val; dsimp; grind

theorem cap_cones (L x y C t : Rat) :
    C - along L t x y = most ((C-x)-t) (t+(C-(L+y))) := by
  unfold along least most; split <;> split <;> grind

variable {i : Leg Rat} {L a b x y s : Rat}
theorem fits_coordinate (ho : Fixed i (coneLines L a b x y s)) (r : Bool) :
    Fits i (coneLines L a b x y s) (coordinate L a b x y s r) := by
  have hl : Fits i (coneLines L a b x y s) (fun t => t+a) :=
    ⟨rising a,by simp [coneLines],fun t _ => (rise_val a t).symm⟩
  have hr : Fits i (coneLines L a b x y s) (fun t => L-t+b) := by
    refine ⟨falling (L+b),by simp [coneLines],?_⟩
    intro t _
    rw [fall_val]; grind
  have ht : Fits i (coneLines L a b x y s) (fun t => along L t a b) := hl.least hr ho
  apply ht.least _ ho
  cases r with
  | true =>
    refine ⟨Line.flat (ceilingBand s),by simp [coneLines],?_⟩
    intro t _
    simp only [if_true,Line.flat_val]
    grind
  | false =>
    have hm : Fits i (coneLines L a b x y s) (fun t => (ceilingBand s-x)-t) :=
      ⟨falling (ceilingBand s-x),by simp [coneLines],fun t _ => (fall_val _ t).symm⟩
    have hn : Fits i (coneLines L a b x y s) (fun t => t+(ceilingBand s-(L+y))) :=
      ⟨rising (ceilingBand s-(L+y)),by simp [coneLines],fun t _ => (rise_val _ t).symm⟩
    exact (hm.most hn ho).congr (fun t _ => cap_cones L x y _ t)

theorem coordinate_side (ho : Fixed i (coneLines L a b x y s)) (r : Bool) :
    (∀ t, On i t → coordinate L a b x y s r t ≤ s) ∨
    (∀ t, On i t → s ≤ coordinate L a b x y s r t) :=
  (fits_coordinate ho r).compare_const ho (by simp [coneLines])
end ConstrainedForest.Piecewise
