import OrderedTiles
/-! Nested disjoint families with any number of outputs per input. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α β : Type} {V : List α} {Z U : List (List α)}
    {f : β → List α} {g : β → List (List α)} {S : List β}
namespace Pieces
theorem combine (h : Pieces V U) (k : Pieces V Z)
    (he : ∀ a ∈ U.flatten, a ∉ Z.flatten) : Pieces V (U++Z) := by
  refine ⟨List.nodup_append.mpr ⟨h.unique,k.unique,?_⟩,?_,?_,?_⟩
  · intro A ha B hb hab
    subst B
    obtain ⟨x,hx⟩ := h.nonempty _ ha
    exact he x (List.mem_flatten.mpr ⟨A,ha,hx⟩) (List.mem_flatten.mpr ⟨A,hb,hx⟩)
  · intro A ha
    exact (List.mem_append.mp ha).elim (h.nonempty A) (k.nonempty A)
  · intro A ha
    exact (List.mem_append.mp ha).elim (h.within A) (k.within A)
  · intro A ha B hb x hx hy
    rcases List.mem_append.mp ha with ha|ha <;> rcases List.mem_append.mp hb with hb|hb
    · exact h.separate _ ha _ hb x hx hy
    · exact False.elim (he x (List.mem_flatten.mpr ⟨A,ha,hx⟩) (List.mem_flatten.mpr ⟨B,hb,hy⟩))
    · exact False.elim (he x (List.mem_flatten.mpr ⟨B,hb,hy⟩) (List.mem_flatten.mpr ⟨A,ha,hx⟩))
    · exact k.separate _ ha _ hb x hx hy

theorem concat (h : Pieces V (S.map f)) (hg : ∀ s ∈ S, Pieces (f s) (g s)) :
    Pieces V (S.flatMap g) := by
  induction S with
  | nil => exact empty _
  | cons b S ih =>
    rw [List.map_cons] at h
    obtain ⟨hne,hd⟩ := List.nodup_cons.mp h.unique
    have ht := ih (h.limit ⟨hd,fun _ hx => List.mem_cons_of_mem _ hx⟩)
      (fun _ hx => hg _ (List.mem_cons_of_mem _ hx))
    have hb := hg b (by simp)
    rw [List.flatMap_cons]
    apply combine (hb.enlarge (h.within _ (List.mem_cons_self ..))) ht
    intro x hx hy
    obtain ⟨A,ha,hv⟩ := List.mem_flatten.mp hy
    obtain ⟨c,hc,hw⟩ := List.mem_flatMap.mp ha
    have hm : f c ∈ S.map f := List.mem_map.mpr ⟨c,hc,rfl⟩
    have he := h.separate _ (List.mem_cons_self ..) _ (List.mem_cons_of_mem _ hm)
      x (hb.flat.incl _ hx) (((hg c (List.mem_cons_of_mem _ hc)).within _ hw).incl _ hv)
    exact hne (he.symm ▸ hm)
end Pieces
end ConstrainedForest
