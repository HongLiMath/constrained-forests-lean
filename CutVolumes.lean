import LiftPair
/-! Capacities between lists of children. Each ordered pair is counted once. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

def vol (w : α → α → Rat) (U W : List α) := rs U fun x => rs W (w x)
def cut (h : α → Rat) (w : α → α → Rat) (U : List α) := rs U h-vol w U U
def out (h : α → Rat) (w : α → α → Rat) (V : List α) (x : α) := h x-rs V (w x)

structure Matrix (V : List α) (w : α → α → Rat) : Prop where
  nn : ∀ x ∈ V, ∀ y ∈ V, 0 ≤ w x y
  symm : ∀ x ∈ V, ∀ y ∈ V, w x y=w y x
  diag : ∀ x ∈ V, w x x=0

structure System (V : List α) (h : α → Rat) (w : α → α → Rat) : Prop extends Matrix V w where
  unique : V.Nodup
  outer : ∀ x ∈ V, 0 ≤ out h w V x
  lower : ∀ U, Subfamily V U → (∃ x, x ∈ U) → 2 ≤ cut h w U

theorem vol_left (w : α → α → Rat) (U W S : List α) :
    vol w (U++W) S=vol w U S+vol w W S := rs_append _ _ _
theorem vol_right (w : α → α → Rat) (U W S : List α) :
    vol w S (U++W)=vol w S U+vol w S W := by simp only [vol,rs_append,rs_add]

theorem vol_single (w : α → α → Rat) (U : List α) (x : α) : vol w [x] U = rs U (w x) := by
  simp [vol]

theorem all_out (h : α → Rat) (w : α → α → Rat) (V : List α) :
    rs V (out h w V) = cut h w V := by unfold out; rw [rs_sub]; rfl

namespace Matrix
variable (m : Matrix V w)
include m

theorem pos (hu : InSet V U) (hs : InSet V S) : 0 ≤ vol w U S :=
  rs_nonneg fun _ ha => rs_nonneg fun _ hb => m.nn _ (hu _ ha) _ (hs _ hb)

theorem swap (hu : InSet V U) (hs : InSet V S) : vol w U S = vol w S U := by
  rw [vol,vol,rs_swap]
  exact rs_congr fun _ ha => rs_congr fun _ hb => m.symm _ (hu _ hb) _ (hs _ ha)

theorem zero (hx : x ∈ V) : vol w [x] [x] = 0 := by simp [vol,m.diag _ hx]
theorem one (hx : x ∈ V) (h : α → Rat) : cut h w [x] = h x := by
  rw [cut,m.zero hx]; simp; grind

theorem merge (hu : InSet V U) (hs : InSet V S) (h : α → Rat) :
    cut h w U + cut h w S = cut h w (U++S)+2*vol w U S := by
  rw [cut,cut,cut,rs_append,vol_left,vol_right,vol_right,m.swap hs hu]
  grind
end Matrix
end ConstrainedForest.Cuts
