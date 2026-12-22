import BookSelection
/-! Grouping a division yields a division of the same set, with
mask-valued sets computed by explicit Boolean unions. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open Planar BSet
variable {n : Nat} {P A C : Mask n} {V U W : List (Mask n)}
    {Z : List (List (Mask n))} {x : Fin n}

namespace Division
variable (h : Division P V)
include h
theorem group_live (hs : Pieces V Z) (hu : U ∈ Z) : Live (unite U) := by
  obtain ⟨A,ha⟩ := hs.nonempty _ hu
  obtain ⟨v,hv⟩ := h.live A ((hs.within _ hu).incl _ ha)
  exact ⟨v,sub_unite ha v hv⟩

theorem group_owner (hs : Pieces V Z) (hu : U ∈ Z) (hw : W ∈ Z)
    (hx : unite U x = true) (hy : unite W x = true) : U=W := by
  obtain ⟨A,ha,h1⟩ := in_unite.mp hx
  obtain ⟨B,hb,h2⟩ := in_unite.mp hy
  have he := h.separate _ ((hs.within _ hu).incl _ ha) _ ((hs.within _ hw).incl _ hb) x h1 h2
  exact hs.separate _ hu _ hw _ ha (he.symm ▸ hb)

theorem grouping (hz : Grouping V Z) : Division P (Z.map unite) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ hz.unique
    intro U W hu hw hn he
    obtain ⟨i,hi⟩ := h.group_live hz.pieces hu
    exact hn (h.group_owner hz.pieces hu hw hi (he ▸ hi))
  · intro A ha
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ha
    exact h.group_live hz.pieces hu
  · intro A ha
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ha
    exact unite_sub (fun _ hb => h.below _ ((hz.within _ hu).incl _ hb))
  · intro i hi
    obtain ⟨A,ha,hx⟩ := h.covers i hi
    obtain ⟨U,hu,he⟩ := hz.cover A ha
    exact ⟨_,List.mem_map.mpr ⟨U,hu,rfl⟩,sub_unite he _ hx⟩
  · intro A ha B hb i hx hy
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨W,hw,rfl⟩ := List.mem_map.mp hb
    exact congrArg unite (h.group_owner hz.pieces hu hw hx hy)

theorem before_group (hs : Pieces V Z) (hu : U ∈ Z) (ha : A ∈ V) (hx : A x = true)
    (he : unite U x = true) : A ∈ U := by
  obtain ⟨D,hd,hv⟩ := in_unite.mp he
  rwa [h.separate _ ha _ ((hs.within _ hu).incl _ hd) x hx hv]
end Division
end ConstrainedForest.Strata
