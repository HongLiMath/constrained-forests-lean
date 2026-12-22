import LeafPlan
/-! Counting leaves in unmatched singletons and matched pairs. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
def leafNumber := leaves (H.positions d M xs q N) (H.slotTree d M xs q N)
def soundSlot (P : Position I) :=
  regular (H.positions d M xs q N) (H.skeleton d M xs q N) (H.slotTree d M xs q N) P &&
    decide (P.length=2)

variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn
theorem positions_many (xs : List (Link I)) :
    2 ≤ (H.positions d M xs q N).length := by
  have hl := (h.coarse.member _ hq).2.1
  obtain ⟨a,ha,hne⟩ := hl.other hl.many hl.first_mem
  obtain ⟨P,hp,hv⟩ := (h.position_family hm hq hn xs).cover a ha
  have hf := h.fixed_slot hm hq hn xs
  have hne' : P ≠ [q.firstKid] := by
    rintro rfl; exact hne (List.mem_singleton.mp hv)
  simpa using (Subfamily.pair hp hf hne').size

theorem missing_pair (hp : P ∈ H.positions d M xs q N) (he : P.length ≠ 2) :
    P ∈ (H.solitary d M xs q N).map (fun a => [a]) := by
  rcases h.slot_shape hm hq hn hp with h'|⟨a,b,rfl,_⟩
  · exact List.mem_map.mpr h'
  · exact False.elim (he rfl)

theorem leaf_yield (xs : List (Link I)) :
    H.leafNumber d M xs q N ≤
      3*(H.leafPieces d M xs q N).length + (H.solitary d M xs q N).length := by
  have hs := (h.leaf_selection hm hq hn xs).2.2
  let V := H.positions d M xs q N
  let T := H.slotTree d M xs q N
  have hd : (V.filter (leaf T)).Nodup :=
    (h.position_family hm hq hn xs).unique.sublist List.filter_sublist
  have he : InSet (H.matchedLeaves d M xs q N ++
      (H.solitary d M xs q N).map (fun a => [a])) (V.filter (leaf T)) := by
    intro P hp
    obtain ⟨hm',hl⟩ := List.mem_filter.mp hp
    apply List.mem_append.mpr
    by_cases h2 : P.length=2
    · exact .inl (matched_leaf_iff.mpr ⟨hm',hl,h2⟩)
    · exact .inr (h.missing_pair hm hq hn hm' h2)
  have ht := length_included hd he
  rw [List.length_append,List.length_map] at ht
  rw [leafPieces,List.length_map]
  exact Nat.le_trans ht (Nat.add_le_add_right hs _)

theorem irregular_slots (xs : List (Link I)) :
    FG.count (H.positions d M xs q N) (fun P => !H.soundSlot d M xs q N P) ≤
      10*(H.leafNumber d M xs q N:Rat) + H.unmatched d M xs q N := by
  let V := H.positions d M xs q N
  let G := H.skeleton d M xs q N
  let T := H.slotTree d M xs q N
  have he : FG.count V (fun P => !decide (P.length=2)) ≤ H.unmatched d M xs q N := by
    rw [count_card,← h.solitary_count hm hq hn xs,Rat.natCast_le_natCast]
    have hs : InSet ((H.solitary d M xs q N).map (fun a => [a]))
        (V.filter (fun P => !decide (P.length=2))) := by
      intro P hp
      obtain ⟨hp',hh⟩ := List.mem_filter.mp hp
      exact h.missing_pair hm hq hn hp' (by simpa using hh)
    simpa using length_included ((h.position_family hm hq hn xs).unique.sublist List.filter_sublist) hs
  have ht := (h.local_max hm hq hn xs).ten (contract_supported _ _) (h.positions_many hm hq hn xs)
  refine Rat.le_trans (count_mono ?_) (Rat.le_trans
    (count_union V (fun P => !regular V G T P) (fun P => !decide (P.length=2))) (price_add ht he))
  intro P _ hp
  simpa [soundSlot,V,G,T] using hp
end Placed
end ConstrainedForest.Instance.TrailSystem
