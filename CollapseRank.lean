import Identify
/-! A free link changes the threshold partition by exactly one join. -/
set_option autoImplicit false
namespace ConstrainedForest
theorem Blocks.eq_of_stable {α : Type} {B C : Blocks α}
    (h : ∀ X, B.stable X ↔ C.stable X) : B = C := by
  have h1 := (B.stable_refines (D:=C)).mpr (fun X => (h X).mpr)
  have h2 := (C.stable_refines (D:=B)).mpr (fun X => (h X).mp)
  have he : B.cell = C.cell := by
    funext v
    exact BSet.ext (fun u => ⟨h1 v u,h2 v u⟩)
  cases B
  cases C
  cases he
  rfl

theorem Blocks.join_same {α : Type} {B : Blocks α} {a b : α} (h : B.cell a b = true) :
    B.join a b = B := by
  apply Blocks.eq_of_stable
  intro X
  rw [B.stable_join]
  exact ⟨And.left,fun hs => ⟨hs,hs _ _ h⟩⟩

namespace Kruskal
variable {n : Nat} {P : BSet (Fin n)} {d : Table n} {a b c : Fin n}
structure Ready (P : BSet (Fin n)) (d : Table n) : Prop where
  nn : Nonneg P d
  diag : ∀ i, P i = true → d i i = 0

namespace Ready
variable (h : Ready P d) (ha : P a = true) (hb : P b = true)
include h ha hb
theorem after : Ready P (collapsed d a b) := by
  have hn := collapsed_nn d a b h.nn ha hb
  refine ⟨hn,?_⟩
  intro i hi
  apply Rat.le_antisymm _ (hn _ _ hi hi)
  have := reduced d a b i i
  rwa [h.diag _ hi] at this

theorem level_collapse {s : Rat} (hs : 0 < s) :
    level P (collapsed d a b) s = (level P d s).join a b := by
  apply Blocks.eq_of_stable
  intro X
  rw [Blocks.stable_join,level_free,level_free]
  constructor
  · intro hx
    exact ⟨fun x y h1 h2 he => hx _ _ h1 h2 (le_lt (reduced _ _ _ _ _) he),
      hx _ _ ha hb (by rw [zeroed _ _ _ h.nn ha hb (h.diag _ ha) (h.diag _ hb)]; exact hs)⟩
  · rintro ⟨hx,hab⟩ x y h1 h2 he
    rcases least_lt.mp he with he | he
    · exact hx _ _ h1 h2 he
    have hi : ∀ z, P z = true → toPair d a b z < s → X z = X a := by
      intro z hz hd
      have ht := hx z _ hz (closer_mem d a b ha hb z) hd
      rcases closer_either d a b z with e | e <;> rw [e] at ht <;> grind
    have := toPair_nonneg d a b h.nn ha hb h1
    have := toPair_nonneg d a b h.nn ha hb h2
    unfold viaHub at he
    exact (hi x h1 (by grind)).trans (hi y h2 (by grind)).symm

theorem rank_collapse {s : Rat} (hs : 0 < s) :
    (level P d s).rank P = (level P (collapsed d a b) s).rank P +
      ind (decide (s ≤ bott P d a b)) := by
  rw [h.level_collapse ha hb hs]
  cases he : (level P d s).cell a b with
  | true =>
    rw [Blocks.join_same he,decide_eq_false (Rat.not_le.mpr ((level_iff _ ha hb hs).mp he)),
      ind_false,Rat.add_zero]
  | false =>
    have hn : ¬bott P d a b < s := by
      intro he'
      have := (level_iff _ ha hb hs).mpr he'
      rw [he] at this
      contradiction
    rw [decide_eq_true (Rat.not_lt.mp hn),ind_true]
    exact (level _ _ _).rank_join ha hb he

theorem bott_collapse {c : Fin n} (hc : P c = true) :
    bott P (collapsed d a b) a c = least (bott P d a c) (bott P d b c) := by
  have eq : ∀ s : Rat, 0 < s →
      (bott P (collapsed d a b) a c < s ↔ least (bott P d a c) (bott P d b c) < s) := by
    intro s hs
    rw [least_lt,← level_iff _ ha hc hs,← level_iff _ ha hc hs,← level_iff _ hb hc hs,
      h.level_collapse ha hb hs,Blocks.merge_cells]
    simp [BSet.cup]
  have hl := bott_nonneg (h.after ha hb).nn ha hc
  have hr := least_bound (bott_nonneg h.nn ha hc) (bott_nonneg h.nn hb hc)
  exact Rat.le_antisymm
    (Rat.not_lt.mp (fun he => (Rat.not_lt.mpr Rat.le_refl) ((eq _ (le_lt hr he)).mpr he)))
    (Rat.not_lt.mp (fun he => (Rat.not_lt.mpr Rat.le_refl) ((eq _ (le_lt hl he)).mp he)))
end Ready
end Kruskal
end ConstrainedForest
