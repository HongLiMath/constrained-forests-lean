import Padding
/-! Extend terminal distance profiles to vertices by a maximum over
Lipschitz test functions. Disconnected components need no special case. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal
variable {α : Type} {n : Nat} {P : BSet (Fin n)} {u d : Table n} {G : List (Leg α)}
    {site : Fin n → α}

theorem gap_four (a b c : Rat) : gap (gap a c) (gap b c) ≤ gap a b := by
  have h := gap_tri a b c
  have k := gap_tri b a c
  rw [gap_comm b a] at k
  rw [gap_le]
  grind

structure Stamp (P : BSet (Fin n)) (u : Table n) (site : Fin n → α)
    (G : List (Leg α)) (f : α → Fin n → Rat) : Prop where
  zero : ∀ a, P a = true → f (site a) a = 0
  nn : ∀ x a, P a = true → 0 ≤ f x a
  tri : ∀ x {a b}, P a = true → P b = true → u a b ≤ f x a+f x b
  step : ∀ e ∈ G, Close P (f e.x) (f e.y) e.len

theorem Dominates.stamp (h : Dominates P d site G) (hn : ∃ a, P a = true)
    (hd : ∀ a, P a = true → d a a = 0)
    (hu : ∀ a b, P a = true → P b = true → u a b ≤ d a b) :
    ∃ f, Stamp P u site G f := by
  classical
  let F (i : Fin n) : α → Rat :=
    if hi : P i = true then Classical.choose (h _ hi) else fun _ => 0
  have hs : ∀ i, P i = true → (∀ a, P a = true → F i (site a) = d i a) ∧ Lips G (F i) := by
    intro i hi
    simpa only [F,dif_pos hi] using Classical.choose_spec (h _ hi)
  let q := fun (x : α) (a i : Fin n) => gap (F i x) (d i a)
  let f := fun x a => -depth P (fun i => -q x a i)
  have rep : ∀ x a, ∃ i, P i = true ∧ f x a = q x a i := by
    intro x a
    obtain ⟨i,hi,he,_⟩ := nearest hn (fun i => -q x a i)
    refine ⟨i,hi,?_⟩
    rw [show f x a = -depth P (fun i => -q x a i) from rfl,he]
    grind
  have sup : ∀ x a i, P i = true → q x a i ≤ f x a := by
    intro x a i hi
    have he := depth_le (fun i => -q x a i) hi
    exact (show ∀ t z : Rat, t ≤ -z → z ≤ -t by intros; grind) _ _ he
  have move : ∀ x y l, (∀ i, P i = true → gap (F i x) (F i y) ≤ l) → ∀ a,
      f x a ≤ l+f y a := by
    intro x y l hl a
    obtain ⟨i,hi,he⟩ := rep x a
    have ht : gap (q x a i) (q y a i) ≤ l := Rat.le_trans (gap_four _ _ _) (hl _ hi)
    have := (gap_le.mp ht).1
    have := sup y a i hi
    rw [he]; grind
  refine ⟨f,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,he⟩ := rep (site a) a
    rw [he]; unfold q; rw [(hs i hi).1 a ha,gap_diag]
  · intro x a _
    obtain ⟨i,_,he⟩ := rep x a
    rw [he]; exact gap_nonneg _ _
  · intro x a b ha hb
    apply Rat.le_trans (hu _ _ ha hb)
    apply Rat.le_trans _ (price_add (sup x a a ha) (sup x b a ha))
    unfold q
    rw [hd a ha]
    have aux : ∀ r s : Rat, s ≤ gap r 0+gap r s := by
      intro r s
      have := (gap_le.mp (Rat.le_refl (a:=gap r 0))).1
      have := (gap_le.mp (Rat.le_refl (a:=gap r s))).2
      grind
    exact aux _ _
  · intro e he a _
    exact ⟨move _ _ _ (fun _ hi => (hs _ hi).2 _ he) a,
      move _ _ _ (fun i hi => by rw [gap_comm]; exact (hs i hi).2 _ he) a⟩
end ConstrainedForest
