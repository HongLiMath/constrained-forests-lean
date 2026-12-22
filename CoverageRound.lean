import MenuShores
/-! All low-width cuts of the auxiliary multigraph are tested by a quadratic list. -/
set_option autoImplicit false
namespace ConstrainedForest.Circular
open BSet FG Rect
variable {α β : Type} (V : List α) (r : α → Nat) (P : List β) (e : β → Edge α)
  (c w : β → Rat) (t : Rat) (U : List (BSet α))

variable [DecidableEq α] [DecidableEq β]

variable {V r P e c w t U} {A : BSet α} {p : β} {x y z : α} {b : Bool} {W : Window}

variable {G T : Graph α} {E : CircuitFinder} {B : BSet α} {S : List β}

omit [DecidableEq α] [DecidableEq β] in
theorem supported (hs : ∀ p ∈ P, (e p).1 ∈ V ∧ (e p).2 ∈ V)
    (h : ∀ p ∈ S, p ∈ P) : Supported V (S.map e) := by
  intro f hf
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
  exact hs _ (h _ hp)

omit [DecidableEq α] [DecidableEq β] in
theorem split_mass (hw : ∀ p ∈ P, 0 ≤ w p) (e : β → Edge α) (A B : BSet α) :
    mass P e w A ≤ mass P e w B+mass P e w (mixCut A B) := by
  unfold mass
  rw [← rs_add]
  apply rs_mono
  intro p hp
  rw [straddles_mix,← Rat.mul_add]
  apply Rat.mul_le_mul_of_nonneg_left _ (hw _ hp)
  cases straddles A (e p) <;> cases straddles B (e p) <;> decide +kernel

theorem one_pass (ha : Asinowski) (he : Hierholzer E) (ht : 0 < t)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hc : ∀ p ∈ P, 0 ≤ c p)
    (hs : ∀ p ∈ P, (e p).1 ∈ V ∧ (e p).2 ∈ V) (hx : x ∈ V)
    (h : FG.Tree V T) (hg : Thick V G) :
    let S := pay V P e c w t (shoreMenu V T) G E x
    (∀ p ∈ S, p ∈ P) ∧ t*rs S c ≤ 12*rs P (fun p => w p*c p) ∧
      ∀ A, 1 ≤ width T A → width T A ≤ 2 → width G A ≤ 2 →
        Stable (S.map e) A → mass P e w A < t := by
  obtain ⟨h1,h2,h3⟩ := narrow ha he ht hw hc hs hx hg (shoreMenu V T)
  refine ⟨h1,h2,?_⟩
  intro A hA hl hh hu
  obtain ⟨B,hB,hd⟩ := h.in_menu hA hl
  rw [same_charge hd hs]
  rw [Concordant_width hd hg.support] at hh
  exact h3 _ hB hh (same_stable hd (supported hs h1) hu)
end ConstrainedForest.Circular
