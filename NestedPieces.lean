import DisjointPacking
/-! Combining disjoint positions into disjoint groups of children. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α β : Type} {V A B : List α} {C P Q : List (List α)}
    {R : List (List (List α))} {S : List β} {f : β → List α} {a : α}

theorem Pieces.image (hd : S.Nodup) (hs : ∀ i ∈ S, Subfamily V (f i))
    (hn : ∀ i ∈ S, ∃ a, a ∈ f i)
    (he : ∀ i ∈ S, ∀ j ∈ S, ∀ a ∈ f i, a ∈ f j → i=j) :
    Pieces V (S.map f) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ hd
    intro i j hi hj hne hx
    obtain ⟨v,hv⟩ := hn _ hi
    exact hne (he _ hi _ hj _ hv (hx ▸ hv))
  · intro A hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact hn _ hi
  · intro A hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact hs _ hi
  · intro A hm B hk a ha hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
    exact congrArg f (he _ hi _ hj _ ha hb)

namespace Pieces
variable (h : Pieces V C)
include h
theorem flat : Subfamily V C.flatten := by
  constructor
  · unfold List.Nodup
    rw [List.pairwise_flatten]
    refine ⟨fun _ ha => (h.within _ ha).unique,?_⟩
    apply List.Pairwise.imp_of_mem _ h.unique
    intro A B ha hb hne a hv b hw he
    subst b
    exact hne (h.separate _ ha _ hb a hv hw)
  · intro a ha
    obtain ⟨A,hA,hm⟩ := List.mem_flatten.mp ha
    exact (h.within _ hA).incl _ hm

theorem from_flat (ha : A ∈ C) (hv : a ∈ A) (hp : InSet C P) (he : a ∈ P.flatten) :
    A ∈ P := by
  obtain ⟨B,hb,hw⟩ := List.mem_flatten.mp he
  rwa [h.separate _ ha _ (hp _ hb) a hv hw]

theorem nested_owner (hr : Pieces C R) (hp : P ∈ R) (hq : Q ∈ R)
    (ha : a ∈ P.flatten) (hb : a ∈ Q.flatten) : P=Q := by
  obtain ⟨A,hm,hv⟩ := List.mem_flatten.mp ha
  exact hr.separate _ hp _ hq A hm
    (h.from_flat ((hr.within _ hp).incl _ hm) hv (hr.within _ hq).incl hb)

theorem nested (hr : Pieces C R) : Pieces V (R.map List.flatten) := by
  apply image hr.unique (fun _ hp => (h.limit (hr.within _ hp)).flat) _
    (fun _ hp _ hq _ ha hb => h.nested_owner hr hp hq ha hb)
  intro P hp
  obtain ⟨A,ha⟩ := hr.nonempty _ hp
  obtain ⟨a,hv⟩ := h.nonempty _ ((hr.within _ hp).incl _ ha)
  exact ⟨a,List.mem_flatten.mpr ⟨_,ha,hv⟩⟩
end Pieces

theorem Pieces.only [DecidableEq α] {Z : List (List α)} {f : List α → List α}
    (h : Pieces V Z) (hf : ∀ A ∈ Z, Subfamily A (f A)) (ha : A ∈ Z) (hv : a ∈ A) :
    a ∈ leftover V (Z.map f) ↔ a ∉ f A := by
  rw [mem_leftover]
  constructor
  · exact fun he hz => he.2 (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨A,ha,rfl⟩,hz⟩)
  · intro he
    refine ⟨(h.within _ ha).incl _ hv,?_⟩
    intro hx
    obtain ⟨D,hd,hw⟩ := List.mem_flatten.mp hx
    obtain ⟨B,hb,rfl⟩ := List.mem_map.mp hd
    rw [h.separate _ ha _ hb a hv ((hf _ hb).incl _ hw)] at he
    exact he hw
end ConstrainedForest
