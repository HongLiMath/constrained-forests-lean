import TileRoute
/-! Local tests at a port and the two ends of a green path.
The tests admit partial table extensions in addition to the three basic rules. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint Kruskal
structure Palette (I : Instance) (β : Type) where
  terminal : I.Vertex → β
  outer : Pin I → β
  inner : Key I → Pin I → β
  force : Key I → Bool
  miss : Key I → Key I → Bool

namespace Palette
variable {I : Instance} {β : Type} (A : Palette I β)
    (H : I.TrailSystem) (d : Table I.n) (w : β → β → Rat)
def region : Option (Key I) → Pin I → β
  | none => A.outer
  | some j => A.inner j
def physical (v : Pin I) := A.region (H.sector d v) v
def port (j k : Key I) := A.force j = true ∨
    (A.terminal k.1 = A.terminal k.2 → A.inner j (.site k.1) = A.terminal k.1)
def ends (j k : Key I) :=
  w (A.terminal k.1) (A.inner j (.site k.1)) + w (A.terminal k.2) (A.inner j (.site k.2)) ≤
    w (A.terminal k.1) (A.terminal k.2) + 3*ind (A.miss j k)
def aligned (j k : Key I) := ∃ a, A.inner j = (fun _ => a) ∧
    (A.terminal k.1 = a ∨ A.terminal k.2 = a)
def covered (j k : Key I) :=
  A.inner j (.site k.1) = A.terminal k.1 ∧ A.inner j (.site k.2) = A.terminal k.2

structure Fits : Prop where
  fixed : ∀ a, H.P a = true → A.outer (.site a) = A.terminal a
  port : ∀ j ∈ H.retained d, ∀ k ∈ H.starts d, H.identified d k j → A.port j k
  ends : ∀ j ∈ H.retained d, ∀ k ∈ H.starts d, H.identified d k j → A.ends w j k

variable {A H d w} {j k : Key I}
theorem aligned.port (h : A.aligned j k) : A.port j k := by
  obtain ⟨a,he,hh⟩ := h
  right; intro ht; rw [he]; grind
theorem aligned.ends (h : A.aligned j k) (hw : Test w) : A.ends w j k := by
  obtain ⟨a,he,hh⟩ := h
  have hn := ind_nonneg (A.miss j k)
  unfold Palette.ends
  rw [he]
  rcases hh with hh | hh
  · rw [hh,hw.diag,hw.symm _ a]; grind
  · rw [hh,hw.diag]; grind
theorem covered.port (h : A.covered j k) : A.port j k := Or.inr (fun _ => h.1)
theorem covered.ends (h : A.covered j k) (hw : Charge w) : A.ends w j k := by
  rw [Palette.ends,h.1,h.2,hw.diag,hw.diag]
  have := hw.nn (A.terminal k.1) (A.terminal k.2)
  have := ind_nonneg (A.miss j k)
  grind
theorem miss_ends (h : A.miss j k = true) (hw : Test w) : A.ends w j k := by
  rw [ends,h,ind_true]
  have := hw.top (A.terminal k.1) (A.inner j (.site k.1))
  have := hw.top (A.terminal k.2) (A.inner j (.site k.2))
  have := hw.low (A.terminal k.1) (A.terminal k.2)
  grind
theorem Fits.terminal {y : I.Point} (h : A.Fits H d w) (hp : H.Placed d y)
    {a : I.Vertex} (ha : H.P a = true) : A.physical H d (.site a) = A.terminal a := by
  rw [physical,hp.terminal_sector ha,region,h.fixed a ha]
end Palette
end ConstrainedForest.Instance.TrailSystem
