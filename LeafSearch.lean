import LeafChange
/-! Explicit first-improvement swaps for the number of leaves.
Both orientations of each input edge are candidates. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
variable {α : Type} [DecidableEq α] (V : List α) (G T : Graph α)
def moves := T.flatMap (fun e => (G ++ G.map Prod.swap).map (fun f => (e,f)))
def better (p : Edge α × Edge α) :=
  let U := exchange T p.1 p.2
  linked V U && decide (leaves V T < leaves V U)
def improve := (moves G T).find? (better V T)
def climb : Nat → Graph α → Graph α
  | 0,T => T
  | k+1,T =>
    match improve V G T with
    | none => T
    | some p => climb k (exchange T p.1 p.2)
def leafTree := climb V G V.length (spanning V G)
structure Within : Prop where
  tree : Tree V T
  legal : ∀ e ∈ T, Adj G e.1 e.2
structure Maximal : Prop extends Within V G T where
  closed : ∀ e ∈ T, ∀ f : Edge α, Adj G f.1 f.2 →
    Connected V (exchange T e f) → leaves V (exchange T e f) ≤ leaves V T

variable {V G T} {e f : Edge α} {p : Edge α × Edge α}
omit [DecidableEq α] in
theorem move_iff : p ∈ moves G T ↔ p.1 ∈ T ∧ Adj G p.2.1 p.2.2 := by
  obtain ⟨⟨x,y⟩,a,b⟩ := p
  simp [moves,Adj,Prod.swap] <;> grind

namespace Within
variable (h : Within V G T)
include h
theorem changed_edges (hh : Adj G f.1 f.2) (e : Edge α) :
    ∀ i ∈ exchange T e f, Adj G i.1 i.2 := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · exact hh
  · exact h.legal _ (List.mem_of_mem_erase hi)

theorem changed_support (hg : Supported V G) (hh : Adj G f.1 f.2) (e : Edge α) :
    Supported V (exchange T e f) :=
  fun _ hi => (h.changed_edges hh _ _ hi).vertices hg

theorem improves (hg : Supported V G) (hp : improve V G T = some p) :
    Within V G (exchange T p.1 p.2) ∧ leaves V T < leaves V (exchange T p.1 p.2) := by
  obtain ⟨he,hf⟩ := move_iff.mp (List.mem_of_find?_eq_some hp)
  obtain ⟨hc,ha⟩ := (Bool.and_eq_true _ _).mp (show better V T p = true from List.find?_some hp)
  have hs := h.changed_support hg hf p.1
  refine ⟨⟨⟨h.tree.unique,hs,(linked_iff h.tree.unique hs).mp hc,?_⟩,
    h.changed_edges hf _⟩,of_decide_eq_true ha⟩
  rw [exchange,List.length_cons,List.length_erase_of_mem he,← h.tree.size]
  have := List.length_pos_of_mem he
  omega

theorem stopped (hg : Supported V G) (hp : improve V G T = none) : Maximal V G T := by
  refine ⟨h,?_⟩
  intro i hi j hj hc
  apply Nat.le_of_not_gt
  intro hh
  have hs := h.changed_support hg hj i
  exact (List.find?_eq_none.mp hp) (i,j) (move_iff.mpr ⟨hi,hj⟩)
    ((Bool.and_eq_true _ _).mpr ⟨(linked_iff h.tree.unique hs).mpr hc,decide_eq_true hh⟩)

theorem climbed (hg : Supported V G) {k : Nat} (hk : V.length ≤ leaves V T + k) :
    Maximal V G (climb V G k T) := by
  induction k generalizing T with
  | zero =>
    apply h.stopped hg
    cases he : improve V G T with
    | none => rfl
    | some p =>
      have := (h.improves hg he).2
      have hu : leaves V (exchange T p.1 p.2) ≤ V.length := List.length_filter_le _ _
      omega
  | succ k ih =>
    rw [climb]
    split
    next hp => exact h.stopped hg hp
    next p hp =>
      obtain ⟨ht,hl⟩ := h.improves hg hp
      exact ih ht (by omega)
end Within

theorem leafTree_spec (hd : V.Nodup) (hn : V ≠ []) (hg : Supported V G)
    (hc : Connected V G) : Maximal V G (leafTree V G) := by
  obtain ⟨ht,hs⟩ := hc.spanning_tree hd hg hn
  have hh : Within V G (spanning V G) := ⟨ht,fun i hi => .inl (hs.incl _ hi)⟩
  exact hh.climbed hg (Nat.le_add_left _ _)
end ConstrainedForest.FG
