import ChildColors
/-! Enumerate all low-degree required children in a single test.
Empty and singleton families are allowed. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Strata Off Paint BSet
theorem index_unique {α : Type} {xs : List α} (h : xs.Nodup) {i j : Fin xs.length}
    (he : xs.get i = xs.get j) : i=j := by
  have hh := List.pairwise_iff_getElem.mp h
  by_cases hl : i.val < j.val
  · exact False.elim (hh _ _ i.isLt j.isLt hl he)
  by_cases hr : j.val < i.val
  · exact False.elim (hh _ _ j.isLt i.isLt hr he.symm)
  exact Fin.ext (by omega)

theorem list_restore {α : Type} (xs : List α) :
    (List.finRange xs.length).map xs.get = xs := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_map,List.getElem_finRange]
  rfl

theorem rs_indices {α : Type} (xs : List α) (f : α → Rat) :
    rs (List.finRange xs.length) (fun i => f (xs.get i)) = rs xs f := by
  rw [← rs_map, list_restore]

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n)

def light (A : I.Cut) := I.f A && decide (H.bar d M A ≤ 11/5)
def selected := q.kids.filter (H.light d M)
def kidColors := (H.selected d M q).get
def kidRows := H.conflictCheck d M (H.kidColors d M q)
def heavy (A : I.Cut) := decide (11/5 < H.bar d M A)
def largeLoad := rs q.kids (fun A => ind (H.heavy d M A) * H.bar d M A)

variable {H d M q} {s : I.Site} {L : Book I.n} {A C : I.Cut}
theorem selected_iff : A ∈ H.selected d M q ↔
    A ∈ q.kids ∧ I.f A = true ∧ H.bar d M A ≤ 11/5 := by simp [selected,light]

theorem kid_mem (i : Fin (H.selected d M q).length) :
    H.kidColors d M q i ∈ q.kids ∧ I.f (H.kidColors d M q i) = true ∧
    H.bar d M (H.kidColors d M q i) ≤ 11/5 :=
  selected_iff.mp (List.get_mem _ i)

theorem kid_apart (hl : q.Legal) : apart (H.kidColors d M q) := by
  intro i j x ha hb
  exact index_unique (hl.unique.filter _) (hl.separate _ (kid_mem i).1 _ (kid_mem j).1 _ ha hb)

namespace Arena
variable (h : H.Arena d M s)
include h
theorem small_bar (hs : sub A H.P) (ha : Live A) (he : H.bar d M A ≤ 11/5) :
    A ∈ H.smallCuts M := by
  have hw : legal H.P (H.outerLinks d M) := (h.placed.outer_table h.ready).valid
  exact (h.placed.in_small h.ready).mpr ⟨hs,ha,
    (show ∀ a z : Rat, 0 ≤ z → a+z ≤ 11/5 → a ≤ 11/5 by intros; grind) _ _ (hw.load A) he⟩

variable (hc : H.Coarse d L) (hq : q ∈ L)
include hc hq
theorem mark_kids : H.Marking d M (H.kidColors d M q) := by
  obtain ⟨hs,hl,_⟩ := hc.member _ hq
  refine ⟨kid_apart hl,?_⟩
  intro i
  obtain ⟨ha,_,he⟩ := kid_mem i
  exact h.small_bar (sub_trans (hl.below _ ha) hs) (hl.live _ ha) he

theorem partial_degree :
    H.surpluses d M (H.kidColors d M q) ≤ income (H.market d M) q := by
  obtain ⟨hs,hl,_⟩ := hc.member _ hq
  unfold surpluses kidColors
  rw [rs_indices (H.selected d M q) (fun A => H.bar d M A - 2),selected,rs_filter,income]
  apply rs_mono
  intro A ha
  rw [market_excess]
  have ht := h.placed.bar_lower h.ready (sub_trans (hl.below _ ha) hs) (hl.live _ ha)
  cases H.light d M A <;> simp only [ind_true,ind_false,Rat.one_mul,Rat.zero_mul]
  · exact (show ∀ a : Rat, 2 ≤ a → 0 ≤ a-2 by intros; grind) _ ht
  · exact Rat.le_refl

theorem heavy_degree :
    H.largeLoad d M q ≤ 11*income (H.market d M) q := by
  obtain ⟨hs,hl,_⟩ := hc.member _ hq
  unfold largeLoad income
  rw [← rs_smul]
  apply rs_mono
  intro A ha
  rw [market_excess]
  have ht := h.placed.bar_lower h.ready (sub_trans (hl.below _ ha) hs) (hl.live _ ha)
  exact (show ∀ r : Rat, 2 ≤ r → ind (decide (11/5 < r))*r ≤ 11*(r-2) by
    intro r hr
    by_cases hh : 11/5 < r <;> simp [hh] <;> grind) _ ht

theorem marked_conflict (hf : H.bufferAt d q.p = false) (ht : I.Tested s.y (H.kidRows d M q)) :
    H.incompatible d M (H.kidColors d M q) ≤
      52*income (H.market d M) q + 5*H.overhead s := by
  have hm := h.placed.whole_colors (X:=H.kidColors d M q) hc hq hf (fun i => (kid_mem i).1)
  exact Rat.le_trans (h.conflict_check (h.mark_kids hc hq) hm ht (fun i => (kid_mem i).2.1))
    (price_add (Rat.mul_le_mul_of_nonneg_left (h.partial_degree hc hq) (by decide +kernel)) Rat.le_refl)
end Arena
end Instance.TrailSystem
end ConstrainedForest
