import ListBounds
/-! The list chosen from distinct bundles has exactly its prescribed
projection and uses only positive original occurrences. -/
set_option autoImplicit false
namespace ConstrainedForest.Bundle
variable {α β : Type} [DecidableEq β] {p : α → β} {xs : List α} {r : α → Rat}
    {m : Law (List β)} {ys : List β} {z : α}

theorem realize_size (p : α → β) (xs : List α) (r : α → Rat) (z : α)
    (hd : ys.Nodup) (hy : InSet (keys p xs) ys) :
    (Law.realize ys (splitLaw p xs r) z).length ≤ xs.length+1 := by
  apply Nat.le_trans (Law.size_realize _ _ _)
  apply Nat.add_le_add_right
  rw [← Rat.natCast_le_natCast,length_flat_sum]
  have he := sum_groups p xs (fun _ => 1)
  simp only [rs_const,Rat.mul_one] at he
  have hn : Nonnegative (keys p xs) (fun b => ((group p xs b).length:Rat)) :=
    fun _ _ => Rat.natCast_nonneg
  apply Rat.le_trans _ (Rat.le_trans (rs_included hd hy hn) (by rw [he]; exact Rat.le_refl))
  apply rs_mono
  intro b _
  exact Rat.natCast_le_natCast.mpr (Law.proportional_count _ _)

theorem restore_size (p : α → β) (xs : List α) (r : α → Rat) (z : α)
    (hs : m.Supports fun t => t.Nodup ∧ InSet (keys p xs) t) :
    (restore z p xs r m).length ≤ m.length*(xs.length+1) :=
  Law.size_bind fun _ hi => realize_size _ _ _ _ (hs _ hi).1 (hs _ hi).2

theorem Restorable.records (h : Restorable p xs r m) {i : Outcome (List α)}
    (hi : i ∈ restore z p xs r m) :
    (∃ j ∈ m, i.val.map p = j.val) ∧ InSet xs i.val ∧ ∀ e ∈ i.val, 0 < r e := by
  obtain ⟨j,hj,hk'⟩ := List.mem_flatMap.mp hi
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hk'
  obtain ⟨g,hg,hg'⟩ := Law.realize_support (z:=z) (t:=k)
    (fun b hb => Bundle.valid p h.nonneg (h.active j hj b hb)) hk
  have ht : ∀ b ∈ j.val, (g b ∈ xs ∧ p (g b) = b) ∧ 0 < r (g b) := by
    intro b hb
    obtain ⟨l,hl,he⟩ := hg' b hb
    obtain ⟨he',hp,_⟩ := Law.proportional_mem.mp hl
    rw [he]
    exact ⟨(mem_group _ _).mp he',hp⟩
  dsimp only
  rw [hg]
  refine ⟨⟨j,hj,?_⟩,?_,?_⟩
  · rw [List.map_map]
    exact (List.map_congr_left (g:=id) (fun b hb => (ht b hb).1.2)).trans (List.map_id _)
  · intro e he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    exact (ht b hb).1.1
  · intro e he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
    exact (ht b hb).2
end ConstrainedForest.Bundle
