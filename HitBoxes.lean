import BoxOptimum
/-! Computable rectangle cover with the weighted three-fold guarantee. -/
set_option autoImplicit false
namespace ConstrainedForest.Rect
variable {α : Type} (P : List α) (x y : α → Nat) (c w : α → Rat)

def solve [DecidableEq α] (R : List Box) (n : Nat) := pull (table P x y c R n P.length) (0,n)

variable {P x y c w} {a p : α} {S T : List α} {k n i j : Nat}

variable {R : List Box} {W : Window} {B : Box} {F : Table α}

theorem factor_three [DecidableEq α] (ha : Asinowski) (hw : ∀ p ∈ P, 0 ≤ w p)
    (hc : ∀ p ∈ P, 0 ≤ c p) (hx : ∀ p ∈ P, x p < n) (hr : ∀ B ∈ R, B.right ≤ n)
    (hf : ∀ B ∈ R, 1 ≤ rs P (fun p => w p*ind (hit x y B p))) :
    let S := solve P x y c R n
    (∀ p ∈ S, p ∈ P) ∧ Hits S x y R ∧ rs S c ≤ 3*rs P (fun p => w p*c p) := by
  obtain ⟨T,ht,he,hh⟩ := comparison ha hw hf c
  have hs : Feasible P x y R (0,n) T :=
    ⟨fun p hp => ⟨ht _ hp,decide_eq_true ⟨Nat.zero_le _,hx p (ht _ hp)⟩⟩,fun _ hb _ => he _ hb⟩
  have hu : (0,n) ∈ windows P x n := mem_window.mpr (by simp [ends])
  obtain ⟨hz,hl⟩ := optimal hc hu hs (List.length_filter_le _ P)
  exact ⟨fun _ hp => (hz.1 _ hp).1,fun B hb =>
    hz.2 B hb (decide_eq_true ⟨Nat.zero_le _,hr B hb⟩),Rat.le_trans hl hh⟩

theorem scaled [DecidableEq α] {t : Rat} (ha : Asinowski) (ht : 0 < t)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hc : ∀ p ∈ P, 0 ≤ c p) (hx : ∀ p ∈ P, x p < n)
    (hr : ∀ B ∈ R, B.right ≤ n)
    (hf : ∀ B ∈ R, t ≤ 2*rs P (fun p => w p*ind (hit x y B p))) :
    let S := solve P x y c R n
    (∀ p ∈ S, p ∈ P) ∧ Hits S x y R ∧ t*rs S c ≤ 6*rs P (fun p => w p*c p) := by
  let u := 2/t
  have he : u*t=2 := Rat.div_mul_cancel (Rat.ne_of_gt ht)
  have hv : 0 ≤ u := by
    apply Rat.not_lt.mp
    intro hh
    have := Rat.mul_lt_mul_of_pos_right hh ht
    grind
  have hl (f : α → Rat) : rs P (fun p => u*w p*f p) = u*rs P (fun p => w p*f p) := by
    simp only [Rat.mul_assoc,rs_smul]
  have hh : ∀ B ∈ R, 1 ≤ rs P (fun p => u*w p*ind (hit x y B p)) := by
    intro B hb
    rw [hl (fun p => ind (hit x y B p))]
    have := Rat.mul_le_mul_of_nonneg_left (hf _ hb) hv
    grind
  obtain ⟨h1,h2,h3⟩ := factor_three ha (w:=fun p => u*w p)
    (fun _ hp => Rat.mul_nonneg hv (hw _ hp)) hc hx hr hh
  refine ⟨h1,h2,?_⟩
  rw [hl] at h3
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h3 (Rat.le_of_lt ht))
    (by rw [← Rat.mul_assoc,← Rat.mul_assoc,show t*3*u=6 by grind];exact Rat.le_refl)

#print axioms scaled
end ConstrainedForest.Rect
