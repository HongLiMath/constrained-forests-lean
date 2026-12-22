import SharedPivot
import SeparatedSides
/-! Above the stable threshold no deleted vertex disconnects the graph. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

variable [DecidableEq α]
def Gap (V : List α) (h : α → Rat) (w : α → α → Rat) (e : Rat) :=
  ∀ U, Subfamily V U → 2 ≤ U.length → U.length < V.length → 2+e ≤ cut h w U

theorem Sparse.intact (s : Sparse V h w G t) (hg : Gap V h w e) (he : 2*t < e) :
    Intact V G := by
  refine ⟨s.unique,s.connected,?_⟩
  intro x hx
  apply Classical.byContradiction
  intro hn
  have hr := without_sub s.unique x
  have hp := side_split hr.unique hn
  have hi := hp.nonsingle s.unique hx
  have h1 := hg _ (back_in hx s.unique hp.left) hi.1.1 hi.1.2
  have h2 := hg _ (back_in hx s.unique hp.right) hi.2.1 hi.2.2
  have h3 := hp.pivot_cut s.toMatrix s.unique hx h
  have h4 := s.across (hr.trans hp.left) (hr.trans hp.right) hp.missing
  have h5 := s.top
  have h6 := s.peak _ hx
  grind
end ConstrainedForest.Cuts
