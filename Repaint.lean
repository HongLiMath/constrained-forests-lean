import Anchors
/-! Choose a terminal in each part and compute the first radius at
which each vertex sees a retained point. The choice is used in the
existence proof, never by the LP algorithm. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Planar
variable {α : Type} {n : Nat}

theorem class_representatives (P : BSet α) {C : α → α → Prop} (h : Equivalence C) :
    ∃ R : α → α, (∀ x, P x = true → P (R x) = true ∧ C x (R x)) ∧
    ∀ x y, P x = true → P y = true → C x y → R x = R y := by
  classical
  let s := fun x y => P y = true ∧ C x y
  let R := fun x => if he : ∃ y, s x y then Classical.choose he else x
  have hn : ∀ x, P x = true → ∃ y, s x y := fun x hx => ⟨x,hx,h.refl _⟩
  have hr : ∀ x, ∀ he : ∃ y, s x y, R x = Classical.choose he := by
    intro x he; exact dif_pos he
  refine ⟨R,fun x hx => ?_,?_⟩
  · rw [hr x (hn x hx)]; exact Classical.choose_spec (hn x hx)
  · intro x y hx hy hxy
    rw [hr x (hn x hx),hr y (hn y hy)]
    have he : s x = s y := by
      funext a
      apply propext
      exact and_congr_right (fun _ =>
        ⟨fun k => h.trans (h.symm hxy) k,fun k => h.trans hxy k⟩)
    exact (show ∀ p q : α → Prop, p=q → ∀ hp : ∃ z, p z, ∀ hq : ∃ z, q z,
      Classical.choose hp = Classical.choose hq by intro p q he; subst q; intros; rfl) _ _ he _ _

namespace Anchors
variable (A : Anchors α n)
structure Repaint (s : Rat) (Q : Patch n) where
  hit : α → Rat
  image : α → Fin n
  early : ∀ x, Q.keep (A.m x) = true → hit x ≤ A.r x
  lip : ∀ e ∈ A.G, gap (hit e.x) (hit e.y) ≤ e.len
  near : ∀ x, s ≤ A.r x → hit x ≤ 4*s → A.P (image x) = true ∧
    A.u (A.m x) (image x) ≤ 40006*A.r x
  same : ∀ e ∈ A.G, e.len ≤ s → hit e.x ≤ 4*s → hit e.y ≤ 4*s → image e.x = image e.y

theorem repaint_exists {s : Rat} (hs : 0 < s) (Q : Patch n) (hq : GoodPatch A.P A.u s Q) :
    Nonempty (A.Repaint s Q) := by
  classical
  let T := fun a => A.P a && Q.keep a
  by_cases he : ∃ a, T a = true
  · have ht : BSet.sub T A.P := fun _ h => (Bool.and_eq_true _ _ |>.mp h).1
    obtain ⟨r,hr,hc⟩ := class_representatives A.P hq.eqv
    let hit := fun x => depth T (A.f x)
    let a := fun x => Classical.choose (nearest he (A.f x))
    have ha : ∀ x, T (a x) = true ∧ hit x = A.f x (a x) :=
      fun x => ⟨(Classical.choose_spec (nearest he (A.f x))).1,
        (Classical.choose_spec (nearest he (A.f x))).2.1⟩
    have hp := fun x => ht _ (ha x).1
    refine ⟨⟨hit,fun x => r (a x),?_,?_,?_,?_⟩⟩
    · intro x hx
      rw [Anchors.r,A.best]
      exact depth_le _ (show T (A.m x) = true by simp [T,A.member x,hx])
    · intro e he'
      have hv := (A.stamp.step e he').restrict ht
      exact gap_shift ⟨hv.shift he,hv.symm.shift he⟩
    · intro x hx hv
      obtain ⟨hb,hr'⟩ := hr _ (hp x)
      have h1 := hq.short (hp x) hb hr'
      have h2 := A.stamp.tri x (A.member x) (hp x)
      rw [← A.best,← (ha x).2] at h2
      have h3 := A.metric.tri (A.member x) (hp x) hb
      unfold Anchors.r at hx ⊢
      exact ⟨hb,by grind⟩
    · intro e hg hl hx hy
      apply hc _ _ (hp _) (hp _)
      apply hq.padded (hp _) (hp _) ((Bool.and_eq_true _ _ |>.mp (ha e.x).1).2)
      have h1 := A.stamp.tri e.x (hp e.x) (hp e.y)
      have h2 := (A.stamp.step e hg _ (hp e.y)).1
      rw [(ha e.x).2] at hx
      rw [(ha e.y).2] at hy
      grind
  · have hn : ∀ x, Q.keep (A.m x) ≠ true :=
      fun x hx => he ⟨A.m x,by simp [T,A.member x,hx]⟩
    have hi : ¬5*s ≤ 4*s := by grind
    refine ⟨⟨fun _ => 5*s,A.m,fun x hx => False.elim (hn x hx),?_,
      fun _ _ hh => False.elim (hi hh),fun _ _ _ hh => False.elim (hi hh)⟩⟩
    intro e he; rw [gap_diag]; exact A.length_nn he
end Anchors
end ConstrainedForest
