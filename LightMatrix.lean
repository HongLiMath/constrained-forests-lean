import CutSubset
/-! A threshold graph and the capacity lost on all ordered missing pairs. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

variable [DecidableEq α]
def light (G : FG.Graph α) (w : α → α → Rat) (x y : α) :=
  if Adj G x y then 0 else w x y

def heavy (V : List α) (w : α → α → Rat) (t : Rat) :=
  generate V (fun x y => decide (x ≠ y) && decide (t ≤ w x y))

theorem Matrix.light_ok (m : Matrix V w) (G : FG.Graph α) : Matrix V (light G w) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy
    rw [light]
    split
    · exact Rat.le_refl
    · exact m.nn _ hx _ hy
  · intro x hx y hy
    have he : Adj G x y ↔ Adj G y x := ⟨Adj.symm,Adj.symm⟩
    simp only [light,he,m.symm x hx y hy]
  · intro x hx
    simp [light,m.diag _ hx]

theorem Matrix.heavy_iff (m : Matrix V w) :
    Adj (heavy V w t) x y ↔ x ∈ V ∧ y ∈ V ∧ x ≠ y ∧ t ≤ w x y := by
  simp only [heavy,adjacent_generated,Bool.and_eq_true,decide_eq_true_iff]
  constructor
  · rintro ⟨hx,hy,hh|hh⟩
    · exact ⟨hx,hy,hh⟩
    · exact ⟨hx,hy,Ne.symm hh.1,by rw [m.symm x hx y hy]; exact hh.2⟩
  · exact fun h => ⟨h.1,h.2.1,.inl h.2.2⟩

theorem Matrix.light_bound (m : Matrix V w) (ht : 0 ≤ t) :
    vol (light (heavy V w t) w) V V ≤ (V.length:Rat)*((V.length:Rat)*t) := by
  rw [← rs_const V,← rs_const V t]
  apply rs_mono
  intro a ha
  apply rs_mono
  intro b hb
  unfold light
  split
  · exact ht
  next he =>
    by_cases hh : a=b
    · subst b; rw [m.diag _ ha]; exact ht
    · exact Rat.le_of_lt (Rat.not_le.mp fun h' => he (m.heavy_iff.mpr ⟨ha,hb,hh,h'⟩))

structure Sparse (V : List α) (h : α → Rat) (w : α → α → Rat) (G : FG.Graph α) (t : Rat)
    : Prop extends System V h w where
  peak : ∀ a ∈ V, h a ≤ 2+t
  top : cut h w V ≤ 2+t
  omitted : vol (light G w) V V ≤ t
  tiny : 100*t ≤ 1
end ConstrainedForest.Cuts
