import OrderedTiles
/-! Consecutive disjoint subintervals form the two children of their union. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α : Type} {V U W : List α}
theorem split_groups (hu : U.Nodup) (hw : W.Nodup) (hu' : ∃ a, a ∈ U) (hw' : ∃ b, b ∈ W)
    (hs : InSet V (U++W)) (ht : InSet (U++W) V) (he : ∀ a ∈ U, a ∉ W) :
    Grouping V [U,W] := by
  have hp : Pieces V [U,W] := by
    have hp := (Pieces.empty V).prepend (P:=W)
      ⟨hw,fun _ hx => hs _ (List.mem_append.mpr (.inr hx))⟩ hw' (by simp)
    exact hp.prepend ⟨hu,fun _ hx => hs _ (List.mem_append.mpr (.inl hx))⟩ hu'
      (by simpa using he)
  refine ⟨hp.unique,hp.nonempty,hp.within,?_,hp.separate⟩
  intro a ha
  rcases List.mem_append.mp (ht _ ha) with hu|hw
  · exact ⟨U,by simp,hu⟩
  · exact ⟨W,by simp,hw⟩

open Planar Strata
variable {n : Nat} {P : Mask n} {X : List (Mask n)} {F : Nat → List (Mask n)}
    {i j k : Nat}
theorem PrefixOrder.fork_division (hf : PrefixOrder X F) (hd : Division P X)
    (hi : i < j) (hj : j < k) (hk : k ≤ X.length) :
    Division (unite (cutSpan F i k)) [unite (cutSpan F i j),unite (cutSpan F j k)] := by
  have ht := Nat.le_trans (Nat.le_of_lt hj) hk
  obtain ⟨ha,hb,hc⟩ := hf.portion_split (Nat.le_of_lt hi) (Nat.le_of_lt hj) hk
  exact (hd.limit (hf.portion_sub i hk)).grouping
    (split_groups (hf.portion_sub i ht).unique (hf.portion_sub j hk).unique
      (hf.portion_live hi ht) (hf.portion_live hj hk) ha hb hc)
end ConstrainedForest
