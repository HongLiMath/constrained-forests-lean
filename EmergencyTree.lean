import ReserveCut
/-! Extract an explicit reserve tree before pricing the augLinks
link set. Reserve edges are never in the capacitated inventory. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal BSet
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (q : Branch I.n)

def Link.backup : Link I → Bool
  | .reserve _ _ => true
  | _ => false
def emergency := (ends M).greedy (reserves d q) (fun _ => 0) q.classes
def augLinks := H.localList d M q ++ emergency d M q
variable {H d M q} {e : Link I}
theorem ordinary_inventory (he : e ∈ H.inventory d M) : e.backup = false := by
  simp only [inventory,List.mem_cons,List.mem_append,List.mem_map] at he
  rcases he with rfl | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl

theorem ordinary_local (he : e ∈ H.localList d M q) : e.backup = false :=
  ordinary_inventory (List.mem_filter.mp he).1

theorem from_reserve (H : I.TrailSystem) (hl : q.Legal) (he : e ∈ reserves d q) :
    e.backup = true ∧ e.localAt q = true ∧ e.length H d ≤ q.p ∧ e.rate H = 0 := by
  obtain ⟨a,b,rfl,ha,hb,hc,hw⟩ := in_reserves.mp he
  exact ⟨rfl,(hl.owns_iff a b).mpr ⟨ha,hb,hc⟩,hw,rfl⟩

namespace Priced
variable (h : H.Priced d) (hq : q ∈ H.book d)
include h hq
theorem emergency_tree (M : Engine I) :
    (ends M).candidate q.top q.classes (reserves d q) (emergency d M q) := by
  have hs := reserve_support d M q
  have ht := Ends.greedy_spec hs (h.reserve_connects hq M) (fun _ => 0)
  exact ⟨ht.unique,fun _ hi => (ht.mem _ hi).1,
    ht.is_tree hs (h.coarse.member _ hq).2.1.nonempty⟩

theorem aug_local (he : e ∈ H.augLinks d M q) :
    e.localAt q = true ∧ (e.backup = true → e.length H d ≤ q.p) := by
  rcases List.mem_append.mp he with he|he
  · exact ⟨(List.mem_filter.mp he).2,fun hh => False.elim
      (Bool.noConfusion ((ordinary_local he).symm.trans hh))⟩
  · have ht := from_reserve H (h.coarse.member _ hq).2.1 ((h.emergency_tree hq M).2.1 _ he)
    exact ⟨ht.2.1,fun _ => ht.2.2.1⟩

theorem aug_support (M : Engine I) : (ends M).supported q.top (H.augLinks d M q) := by
  intro e he
  obtain ⟨_,_,ha,hb,_⟩ := end_info M (h.coarse.member _ hq).2.1 (h.aug_local hq he).1
  exact ⟨ha,hb⟩

theorem aug_connects (M : Engine I) :
    (ends M).connects q.top q.classes (H.augLinks d M q) := by
  intro D hd hn
  obtain ⟨i,hi,ht⟩ := (h.emergency_tree hq M).2.2.2.1 D hd hn
  exact ⟨i,List.mem_append.mpr (.inr hi),ht⟩

theorem aug_backup (M : Engine I) {w : Link I → Rat} (hw : ∀ i, i.backup = true → w i = 2*q.p) :
    (ends M).Backup q.top q.classes (H.augLinks d M q) w (2*q.p) := by
  intro D hd hn
  obtain ⟨i,hi,ht⟩ := (h.emergency_tree hq M).2.2.2.1 D hd hn
  have hr := from_reserve H (h.coarse.member _ hq).2.1 ((h.emergency_tree hq M).2.1 _ hi)
  exact ⟨i,List.mem_append.mpr (.inr hi),ht,by rw [hw i hr.1]; exact Rat.le_refl⟩
end Priced
end ConstrainedForest.Instance.TrailSystem
