import GroupProximity
/-! A point of a short terminal trail and its core scale. -/
set_option autoImplicit false
namespace ConstrainedForest.Kruskal
variable {n : Nat}
theorem Close.chain {P : BSet (Fin n)} {f g k : Fin n → Rat} {u v : Rat}
    (h : Close P f g u) (h' : Close P g k v) : Close P f k (u+v) := by
  intro a ha
  have := h a ha
  have := h' a ha
  grind
theorem Close.here (P : BSet (Fin n)) (f : Fin n → Rat) : Close P f f 0 := by
  intro a _
  rw [Rat.zero_add]
  exact ⟨Rat.le_refl,Rat.le_refl⟩
theorem Close.extend {P : BSet (Fin n)} {f g : Fin n → Rat} {u v : Rat}
    (h : Close P f g u) (he : u ≤ v) : Close P f g v := by
  intro a ha
  exact ⟨Rat.le_trans (h a ha).1 (Rat.add_le_add_right.mpr he),
    Rat.le_trans (h a ha).2 (Rat.add_le_add_right.mpr he)⟩

structure Spot (n : Nat) where
  a : Fin n
  b : Fin n
  l : Rat
  r : Rat
  f : Fin n → Rat

namespace Spot
variable (A : Spot n) (P : BSet (Fin n)) (d : Table n)
def p := bott P d A.a A.b
def cost := A.l+A.r
def loss := A.cost-A.p P d

structure Short : Prop where
  profile : Profile P d A.f
  arms : Arms P A.f A.a A.b A.l A.r
  positive : 0 < A.p P d
  saving : A.loss P d ≤ gammaCF*A.p P d
end Spot
end ConstrainedForest.Kruskal

namespace ConstrainedForest.Instance.TrailSystem
open Kruskal
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def together (A B : Spot I.n) := H.sameGroup d A.a A.b B.a B.b
def scale (p : Rat) := H.theta d p * p

structure BandHit (f : I.Vertex → Rat) (A : Spot I.n) (p z : Rat) : Prop where
  candidate : A.Short H.P d
  comparable : H.fineLabel d (A.p H.P d) = H.fineLabel d p
  maximum : A.p H.P d ≤ p
  nearby : Close H.P f A.f z
  nonnegative : 0 ≤ z
  radius : 5*z ≤ H.scale d p
  deep : H.scale d p ≤ depth H.P f

theorem scale_positive {p : Rat} (hp : 0 < p) : 0 < H.scale d p :=
  Rat.mul_pos (lt_le (hp_pos _) (H.theta_range d p).1) hp

namespace BandHit
variable {H : I.TrailSystem} {d : Table I.n} {f : I.Vertex → Rat} {A : Spot I.n} {p z : Rat}
    (h : H.BandHit d f A p z)
include h
theorem max_pos : 0 < p := lt_le h.candidate.positive h.maximum
theorem height : 0 < depth H.P f := lt_le (H.scale_positive d h.max_pos) h.deep
theorem reach : 5*z ≤ depth H.P f := Rat.le_trans h.radius h.deep
theorem into_scale : 4096*H.alpha d (A.p H.P d)*A.p H.P d ≤ H.scale d p := by
  have hh := (H.theta_range d (A.p H.P d)).2.1
  have he := (H.fine_agree d h.candidate.positive h.max_pos h.comparable).2.2.1
  rw [he] at hh
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hh (Rat.le_of_lt h.candidate.positive))
    (Rat.mul_le_mul_of_nonneg_left h.maximum
      (Rat.le_trans (Rat.le_of_lt (hp_pos _)) (H.theta_range d p).1))
theorem alpha_small : 4096*H.alpha d (A.p H.P d)*A.p H.P d ≤ depth H.P f :=
  Rat.le_trans h.into_scale h.deep
theorem gamma_small' : 4096*gammaCF*A.p H.P d ≤ depth H.P f :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left (H.alpha_range d _).1 (by decide +kernel))
    (Rat.le_of_lt h.candidate.positive)) h.alpha_small
theorem terminal_near :
    A.f A.a ≤ (1+gammaCF)*p ∧ A.f A.b ≤ (1+gammaCF)*p := by
  have aux : ∀ l r x y a b g : Rat, 0 < g → 0 ≤ x → 0 ≤ y → x ≤ l → y ≤ r →
      l+r-a ≤ g*a → a ≤ b → x ≤ (1+g)*b ∧ y ≤ (1+g)*b := by
    intro l r x y a b g hg _ _ _ _ _ he
    have := Rat.mul_le_mul_of_nonneg_left he (Rat.le_of_lt hg)
    grind
  have hi := h.candidate
  exact aux _ _ _ _ _ _ _ gamma_pos (hi.profile.pos _ hi.arms.left) (hi.profile.pos _ hi.arms.right)
    hi.arms.fromLeft hi.arms.fromRight hi.saving h.maximum
end BandHit
end ConstrainedForest.Instance.TrailSystem
