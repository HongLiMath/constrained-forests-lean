import MatchingCells
/-! List-valued partitions, keeping the original vertex labels
at the contracted vertices. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α β : Type} (V : List β) (C : List (List β))
structure Grouping : Prop where
  unique : C.Nodup
  nonempty : ∀ A ∈ C, ∃ v, v ∈ A
  within : ∀ A ∈ C, Subfamily V A
  cover : ∀ v ∈ V, ∃ A ∈ C, v ∈ A
  separate : ∀ A ∈ C, ∀ B ∈ C, ∀ v ∈ A, v ∈ B → A = B

namespace Matching
variable {m : List α} {V : List β} {hit : α → β → Bool} {A B : List β} {v : β}
theorem cell_iff :
    A ∈ cells m V hit ↔ (∃ i ∈ m, endsOf V hit i = A) ∨ ∃ v ∈ alone m V hit, [v] = A :=
  by simp only [cells,List.mem_append,List.mem_map]

theorem covered (m : List α) (hit : α → β → Bool) (hv : v ∈ V) :
    ∃ A ∈ cells m V hit, v ∈ A := by
  cases he : m.any (fun i => hit i v) with
  | true =>
    obtain ⟨i,hi,he'⟩ := List.any_eq_true.mp he
    exact ⟨_,cell_iff.mpr (.inl ⟨_,hi,rfl⟩),mem_ends.mpr ⟨hv,he'⟩⟩
  | false =>
    have ht : v ∈ alone m V hit := List.mem_filter.mpr ⟨hv,by simp [he]⟩
    exact ⟨_,cell_iff.mpr (.inr ⟨_,ht,rfl⟩),List.mem_singleton.mpr rfl⟩

theorem apart_single {i : α} (hi : i ∈ m) (hv : v ∈ alone m V hit) :
    v ∉ endsOf V hit i := by
  intro hh
  exact Bool.noConfusion (((mem_alone.mp hv).2 i hi).symm.trans (mem_ends.mp hh).2)

namespace On
variable (h : On m V hit)
include h
theorem distinct_cells : (cells m V hit).Nodup := by
  unfold cells List.Nodup
  rw [List.pairwise_append,List.pairwise_map,List.pairwise_map]
  refine ⟨?_,?_,?_⟩
  · apply List.Pairwise.imp_of_mem _ h.edges
    intro i j hi hj hn he
    obtain ⟨a,b,hab,_⟩ := h.pair hi
    have hv : a ∈ endsOf V hit i := by simp [hab]
    exact hn (h.unique_owner hi hj hv (by rw [← he]; exact hv))
  · have hd : (alone m V hit).Nodup := h.unique.sublist List.filter_sublist
    exact hd.imp (fun hn he => hn (List.cons.inj he).1)
  · intro A ha B hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    intro he
    apply apart_single hi hv
    rw [he]
    exact List.mem_cons_self

theorem separate_cells (ha : A ∈ cells m V hit) (hb : B ∈ cells m V hit)
    (hx : v ∈ A) (hy : v ∈ B) : A = B := by
  rcases cell_iff.mp ha with ⟨i,hi,rfl⟩|⟨x,hx',rfl⟩ <;>
    rcases cell_iff.mp hb with ⟨j,hj,rfl⟩|⟨y,hy',rfl⟩
  · rw [h.unique_owner hi hj hx hy]
  · rw [List.mem_singleton.mp hy] at hx
    exact False.elim (apart_single hi hy' hx)
  · rw [List.mem_singleton.mp hx] at hy
    exact False.elim (apart_single hj hx' hy)
  · rw [← List.mem_singleton.mp hx,← List.mem_singleton.mp hy]

theorem grouping : Grouping V (cells m V hit) := by
  refine ⟨h.distinct_cells,?_,?_,fun _ hv => covered m hit hv,?_⟩
  · intro A ha
    rcases cell_iff.mp ha with ⟨i,hi,rfl⟩|⟨x,_,rfl⟩
    · obtain ⟨a,b,he,_⟩ := h.pair hi
      exact ⟨a,by simp [he]⟩
    · exact ⟨x,List.mem_cons_self⟩
  · intro A ha
    rcases cell_iff.mp ha with ⟨i,_,rfl⟩|⟨x,hx,rfl⟩
    · exact Subfamily.filtered h.unique _
    · refine ⟨by simp,?_⟩
      intro v hv
      rw [List.mem_singleton.mp hv]; exact (mem_alone.mp hx).1
  · exact fun _ ha _ hb _ hx hy => h.separate_cells ha hb hx hy

theorem unmatched_count :
    ((alone m V hit).length:Rat) = (V.length:Rat)-2*(m.length:Rat) := by
  have ht : rs V (fun v => ind (!(m.any (fun i => hit i v)))) +
      rs V (fun v => rs m (fun i => ind (hit i v))) = (V.length:Rat) := by
    rw [← rs_add,← Rat.mul_one (V.length:Rat),← rs_const]
    apply rs_congr
    intro v hv
    rw [h.count_one hv]
    cases m.any (fun i => hit i v) <;> simp
  rw [rs_ind,rs_swap V m (fun v i => ind (hit i v))] at ht
  have hh : rs m (ends V hit) = 2*(m.length:Rat) := by
    rw [rs_congr (g:=fun _ => 2) (fun i hi => h.two i hi),rs_const,Rat.mul_comm]
  change ((alone m V hit).length:Rat) + rs m (ends V hit) = _ at ht
  rw [hh] at ht
  grind
end On
end Matching
end ConstrainedForest
