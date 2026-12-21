import Average
/-! Inclusion-minimal minimum extensions using only pinned mincuts.
A single deterministic sweep suffices, even with ties. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

theorem pin_subset (A U X : I.Cut) : I.pins A (compl U) X ↔ sub A X ∧ sub X U := by
  unfold pins
  apply and_congr_right
  intro _
  unfold disj sub compl
  constructor
  · intro h v hv
    have := h v
    cases hh : U v <;> grind
  · intro h v hv
    have := h v
    cases hh : X v <;> grind

def tightExtension (y : I.Point) (cut : I.PinCut) (A S : I.Cut) (v : I.Vertex) : I.Cut :=
  if A v then S else
    let X := cut A (compl (diff S (Proper.singleton v)))
    if I.capY y X ≤ I.capY y S then X else S

theorem tight_step {y : I.Point} {cut : I.PinCut} (hm : I.MinPins y cut)
    {A S : I.Cut} (ha : sub A S) (v : I.Vertex) :
    let W := I.tightExtension y cut A S v
    sub A W ∧ sub W S ∧ I.capY y W ≤ I.capY y S ∧
    ∀ T, sub A T → sub T W → I.capY y T ≤ I.capY y W → W v = true → T v = true := by
  unfold tightExtension
  cases he : A v with
  | true =>
    simp only [if_true]
    exact ⟨ha,sub_refl _,Rat.le_refl,fun _ ht _ _ _ => ht _ he⟩
  | false =>
    let U := diff S (Proper.singleton v)
    have hu : sub A U := by
      intro i hi
      have hn : i ≠ v := by intro e; subst i; grind
      simp [U,diff,ha _ hi,Proper.singleton,hn]
    let X := cut A (compl U)
    have hx := (I.pin_subset A U X).mp (hm _ _ U ((I.pin_subset _ _ _).mpr ⟨hu,sub_refl _⟩)).1
    simp only [Bool.false_eq_true,if_false]
    split
    next h =>
      have hs : sub U S := cap_left _ _
      refine ⟨hx.1,sub_trans hx.2 hs,h,?_⟩
      intro T _ _ _ hv
      have h0 := hx.2 _ hv
      simp [U,diff,Proper.singleton] at h0
    next h =>
      refine ⟨ha,sub_refl _,Rat.le_refl,?_⟩
      intro T ht hs hc _
      cases hv : T v with
      | true => rfl
      | false =>
        have hsub : sub T U := by
          intro i hi
          have hn : i ≠ v := by intro e; subst i; grind
          simp [U,diff,hs _ hi,Proper.singleton,hn]
        exact False.elim (h (Rat.le_trans (hm A (compl U) T
          ((I.pin_subset _ _ _).mpr ⟨ht,hsub⟩)).2 hc))

def sweep (y : I.Point) (cut : I.PinCut) (A : I.Cut) : List I.Vertex → I.Cut → I.Cut
  | [], S => S
  | v::vs, S => sweep y cut A vs (I.tightExtension y cut A S v)

theorem sweep_spec {y : I.Point} {cut : I.PinCut} (hm : I.MinPins y cut)
    {A S : I.Cut} (ha : sub A S) (vs : List I.Vertex) :
    let W := I.sweep y cut A vs S
    sub A W ∧ sub W S ∧ I.capY y W ≤ I.capY y S ∧
    ∀ T, sub A T → sub T W → I.capY y T ≤ I.capY y W → ∀ v ∈ vs, W v = true → T v = true := by
  induction vs generalizing S with
  | nil => exact ⟨ha,sub_refl _,Rat.le_refl,by simp⟩
  | cons v vs ih =>
    obtain ⟨h1,h2,h3,h4⟩ := I.tight_step hm ha v
    obtain ⟨k1,k2,k3,k4⟩ := ih h1
    refine ⟨k1,sub_trans k2 h2,Rat.le_trans k3 h3,?_⟩
    intro T ht hs hc u hu hv
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h4 T ht (sub_trans hs k2) (Rat.le_trans hc k3) (k2 _ hv)
    · exact k4 T ht hs hc u hu hv

def extension (y : I.Point) (cut : I.PinCut) (A V : I.Cut) :=
  I.sweep y cut A (List.finRange I.n) (cut A (compl V))

structure MinExtension (y : I.Point) (A V K : I.Cut) : Prop where
  inside : sub K V
  contains : sub A K
  minimum : ∀ X, sub A X → sub X V → I.capY y K ≤ I.capY y X
  minimal : ∀ X, sub A X → sub X K → I.capY y X ≤ I.capY y K → K = X

theorem extension_spec {y : I.Point} {cut : I.PinCut} (hm : I.MinPins y cut)
    {A V : I.Cut} (ha : sub A V) : I.MinExtension y A V (I.extension y cut A V) := by
  have hx := (I.pin_subset _ _ _).mp (hm _ _ V ((I.pin_subset _ _ _).mpr ⟨ha,sub_refl _⟩)).1
  obtain ⟨h1,h2,h3,h4⟩ := I.sweep_spec hm hx.1 (List.finRange I.n)
  refine ⟨sub_trans h2 hx.2,h1,?_,?_⟩
  · intro X he hs
    exact Rat.le_trans h3 (hm _ _ X ((I.pin_subset _ _ _).mpr ⟨he,hs⟩)).2
  · intro X he hs hb
    apply BSet.ext
    exact fun v => ⟨h4 _ he hs hb v (mem_all v),hs v⟩

end ConstrainedForest.Instance
