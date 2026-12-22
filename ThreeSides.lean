import TripleTest
/-! Count a three-color cut as half the sum of the three ordinary cuts.
The cut in the original graph is the one actually submitted to the solver. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Off Kruskal
variable {I : Instance} {n l : Nat}
def flag (i : Fin l) (a : Color l) := decide (a = some i)
theorem shade_flag {X : Fin l → Planar.Mask n} (h : apart X)
    (i : Fin l) (a : Node n) : flag i (shade (hue X) none a) = up (X i) a := by
  cases a with
  | none => rfl
  | some a =>
    change decide (hue X a = some i) = X i a
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,hue_iff h]

theorem three_colors (a : Color 2) : a=none ∨ a=some 0 ∨ a=some 1 := by
  cases a with
  | none => exact .inl rfl
  | some i =>
    have hh : i=0 ∨ i=1 := by omega
    rcases hh with rfl|rfl <;> simp
theorem three_ink (a b : Color 2) :
    2*ink a b = ind (flag 0 a != flag 0 b) + ind (flag 1 a != flag 1 b) +
      ind ((flag 0 a || flag 1 a) != (flag 0 b || flag 1 b)) := by
  rcases three_colors a with rfl|rfl|rfl <;> rcases three_colors b with rfl|rfl|rfl <;>
    decide +kernel

variable {H : I.TrailSystem} {d : Table I.n} {M : Engine I} {s : I.Site}
    {X : Fin 2 → I.Cut} {A : Palette I (Color 2)} (h : H.Arena d M s)
    (hx : H.Marking d M X) (he : A.terminal = hue X)

theorem up_cup (U V : I.Cut) (x : Node I.n) : up (cup U V) x = (up U x || up V x) := by
  cases x <;> rfl

include hx he
theorem Marking.three_degree :
    2*A.prescribed H none ink = H.degree (X 0) + H.degree (X 1) + H.degree (cup (X 0) (X 1)) := by
  rw [Palette.prescribed,degree,degree,degree,← Rat.mul_assoc,Rat.mul_comm 2 I.copySize,
    Rat.mul_assoc,← Rat.mul_add,← Rat.mul_add]
  apply congrArg (I.copySize*·)
  rw [Off.size,Off.size,Off.size,← rs_add,← rs_add,← rs_smul]
  apply rs_congr
  intro p _
  rw [Palette.target,he,three_ink]
  simp only [shade_flag hx.apart,Wire.hit,up_cup]

include h
theorem Arena.triple_lower (ha : A.Fits H d ink)
    (ht : I.Tested s.y (I.tripleRows (A.original H d none)))
    (h0 : I.f (X 0) = true) (h1 : I.f (X 1) = true) (h2 : I.f (cup (X 0) (X 1)) = true) :
    4 ≤ A.actual H d none ink s.scaled := by
  rw [Palette.actual_eq]
  exact triple_test ht.scaled
    (fun e => Rat.mul_nonneg (Rat.le_of_lt (factor_pos threshold_bounds.1)) (h.good.nonneg e))
    ((h.single_req hx ha he _).trans h0) ((h.single_req hx ha he _).trans h1)
    ((h.joint_req hx ha he _ _).trans h2)

def overhead (H : I.TrailSystem) (s : I.Site) := I.capY s.scaled H.K - H.r₀

theorem Arena.triple (ha : A.Fits H d ink)
    (ht : I.Tested s.y (I.tripleRows (A.original H d none)))
    (h0 : I.f (X 0) = true) (h1 : I.f (X 1) = true) (h2 : I.f (cup (X 0) (X 1)) = true) :
    4 ≤ A.prescribed H none ink + 10*A.error H d + H.overhead s :=
  Rat.le_trans (h.triple_lower hx he ha ht h0 h1 h2)
    (ha.lift none h.good h.split h.placed (plain _))
end ConstrainedForest.Instance.TrailSystem
