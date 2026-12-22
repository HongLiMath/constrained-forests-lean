import TwoWaySplit
/-! The first component and its complement certify failure of connectivity. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

variable [DecidableEq α]
def side (V : List α) (G : FG.Graph α) :=
  match V with
  | [] => fun _ : α => false
  | a::vs => (sprout (a::vs) (induced (a::vs) G) a).1
def firstSide (V : List α) (G : FG.Graph α) := splitLeft (side V G) V
def otherSide (V : List α) (G : FG.Graph α) := splitRight (side V G) V

theorem side_split (hd : V.Nodup) (hj : ¬ Joins V G) :
    Separation V G (firstSide V G) (otherSide V G) := by
  cases V with
  | nil => exact False.elim (hj (by simp [Joins,FG.Constant]))
  | cons a vs =>
    let T := a::vs
    have h := sprout_spec hd (induced_support T G) a
    have h1 : Coherent T G (side T G) := fun _ hx _ hy he =>
      (induced_adj.mpr ⟨hx,hy,he⟩).equal h.closed
    refine separation hd h1 ⟨a,List.mem_cons_self,h.grows a (by simp)⟩ ?_
    apply Classical.byContradiction
    intro hn
    have hh : ∀ x ∈ T, side T G x=true := by
      intro x hx
      cases he : side T G x
      · exact False.elim (hn ⟨x,hx,he⟩)
      · rfl
    apply hj
    intro X hx b hb c hc
    have ht := h.trace X ((hx.stable (induced_support T G) (fun _ he =>
      (induced_adj.mp (.inl he)).2.2)).subset h.edges) (X a)
      (fun _ he => congrArg X (of_decide_eq_true he))
    exact (ht b (hh _ hb)).trans (ht c (hh _ hc)).symm

namespace Sparse
variable (s : Sparse V h w G t)
include s
theorem connected : Joins V G := by
  apply Classical.byContradiction
  intro hn
  have hp := side_split s.unique hn
  have h1 := s.lower _ hp.left hp.a
  have h2 := s.lower _ hp.right hp.b
  have h3 := s.merge hp.left.incl hp.right.incl h
  rw [← same_cut s.unique hp.wholeSet.unique hp.equiv] at h3
  have h4 := s.across hp.left hp.right hp.missing
  have h5 := s.top
  have h6 := s.tiny
  grind
end Sparse
end ConstrainedForest.Cuts
