import TraceTable
/-! Project the tree of polygons to a subset of marked vertices.
An attaching atom with no surviving point can use an arbitrary representative. -/
set_option autoImplicit false
namespace ConstrainedForest.Planar
variable {n m : Nat} {P : Mask n} {Q : Mask m} {xs : List (Mask n)}
    {g : Fin m → Fin n}
def pull (g : Fin m → Fin n) (X : Mask n) : Mask m := fun i => X (g i)

theorem attach (hn : ∃ i, Q i = true) (a : Fin n) (xs : List (Mask n)) (g : Fin m → Fin n) :
    ∃ b, Q b = true ∧ ∀ i, Q i = true → agrees xs (g i) a →
      agrees (xs.map (pull g)) i b := by
  by_cases h : ∃ b, Q b = true ∧ agrees xs (g b) a
  · obtain ⟨b,hb,ha⟩ := h
    refine ⟨b,hb,?_⟩
    intro i _ hi X hx
    obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp hx
    exact (hi Y hy).trans (ha Y hy).symm
  obtain ⟨b,hb⟩ := hn
  exact ⟨b,hb,fun i hi ha => False.elim (h ⟨i,hi,ha⟩)⟩

theorem Tree.project (h : Tree P xs) (hn : ∃ i, Q i = true)
    (hs : ∀ i, Q i = true → P (g i) = true) : Tree Q (xs.map (pull g)) := by
  induction h with
  | cell hp =>
    obtain ⟨z,hz⟩ := hp
    apply Tree.cell
    refine ⟨fun i => z (g i),?_⟩
    intro X hx
    obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,hc,hl⟩ := hz Y hy
    exact ⟨l,fun _ hi => hc _ (hs _ hi),fun _ _ hi hj => hl _ _ (hs _ hi) (hs _ hj)⟩
  | @glue xs ys a b _ _ _ _ hh ih ik =>
    obtain ⟨u,hu,hu'⟩ := attach hn a xs g
    obtain ⟨v,hv,hv'⟩ := attach hn b ys g
    rw [List.map_append]
    refine Tree.glue ih ik hu hv ?_
    intro i hi
    exact (hh _ (hs i hi)).imp (hu' _ hi) (hv' _ hi)
  | order _ hp ih => exact Tree.order ih (hp.map _)

theorem Tree.filter (h : Tree P xs) (f : Mask n → Bool) : Tree P (xs.filter f) := by
  induction h with
  | cell hp =>
    obtain ⟨z,hz⟩ := hp
    exact Tree.cell ⟨z,fun _ hx => hz _ (List.mem_filter.mp hx).1⟩
  | glue _ _ ha hb hh ih ik =>
    rw [List.filter_append]
    refine Tree.glue ih ik ha hb ?_
    intro i hi
    exact (hh i hi).imp (fun h X hx => h X (List.mem_filter.mp hx).1)
      (fun h X hx => h X (List.mem_filter.mp hx).1)
  | order _ hp ih => exact Tree.order ih (hp.filter _)
end ConstrainedForest.Planar
