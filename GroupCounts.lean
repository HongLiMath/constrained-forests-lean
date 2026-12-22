import PartTree
/-! A genuine disjoint partition gives exact cardinality identities
for both its flattened children and the assembled trees. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α β : Type} {V : List α} {Z : List (List α)} {g : List α → List β}
theorem length_flatten_as_sum (Z : List (List α)) :
    (Z.flatten.length:Rat) = rs Z (fun P => (P.length:Rat)) := by
  induction Z with
  | nil => simp
  | cons P Z ih =>
    rw [List.flatten_cons,List.length_append,Rat.natCast_add,ih,rs_cons]

theorem Grouping.flat_length (h : Grouping V Z) (hd : V.Nodup) :
    Z.flatten.length = V.length :=
  Nat.le_antisymm h.pieces.flat.size (length_included hd (fun _ hv => List.mem_flatten.mpr (h.cover _ hv)))

theorem Grouping.size_sum (h : Grouping V Z) (hd : V.Nodup) :
    rs Z (fun P => (P.length:Rat)) = (V.length:Rat) := by
  rw [← length_flatten_as_sum,h.flat_length hd]

theorem Grouping.forest_size (h : Grouping V Z) (hd : V.Nodup)
    (ht : ∀ P ∈ Z, ((g P).length:Rat)+1 = P.length) :
    ((Z.flatMap g).length:Rat) + (Z.length:Rat) = V.length := by
  rw [length_flat_sum,← Rat.mul_one (Z.length:Rat),← rs_const,← rs_add,rs_congr ht]
  exact h.size_sum hd

theorem nodup_flat {L : List α} {f : α → List β}
    (hd : L.Nodup) (hu : ∀ a ∈ L, (f a).Nodup)
    (he : ∀ a ∈ L, ∀ b ∈ L, ∀ x ∈ f a, x ∈ f b → a=b) :
    (L.flatMap f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨hu,?_⟩
  apply List.Pairwise.imp_of_mem _ hd
  intro a b ha hb hn x hx y hy hh
  subst y
  exact hn (he _ ha _ hb x hx hy)

theorem Grouping.split_sum (h : Grouping V Z) (hd : V.Nodup) (f : α → Rat)
    (hf : Nonnegative V f) : rs Z (fun P => rs P f) = rs V f := by
  have he : rs Z.flatten f = rs Z (fun P => rs P f) := by
    clear h
    induction Z with
    | nil => simp
    | cons => rw [List.flatten_cons,rs_append,rs_cons]; congr 1
  rw [← he]
  exact Rat.le_antisymm (rs_included h.pieces.flat.unique h.pieces.flat.incl hf)
    (rs_included hd (fun _ hv => List.mem_flatten.mpr (h.cover _ hv))
      (fun _ hw => hf _ (h.pieces.flat.incl _ hw)))
end ConstrainedForest
