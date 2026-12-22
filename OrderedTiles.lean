import LongSpans
/-! Converting ordered gate pairs to disjoint sets of children. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α : Type} [DecidableEq α] {V : List α} {F : Nat → List α} {p : Nat → Bool}
    {l : Nat} {S : List GatePair}
def cutTile (F : Nat → List α) (a : GatePair) := cutSpan F a.1 a.2

theorem Tiled.tiles (h : Tiled V.length p l S) (hd : DenseGaps V.length p)
    (hf : PrefixOrder V F) :
    Pieces V (S.map (cutTile F)) ∧ (S.map (cutTile F)).flatten.length = spanMass S := by
  suffices ∀ T, InSet S T → List.Pairwise (fun a b => a.2 ≤ b.1) T →
      Pieces V (T.map (cutTile F)) ∧ (T.map (cutTile F)).flatten.length = spanMass T from
    this S (fun _ he => he) h.order
  intro T
  induction T with
  | nil => intro _ _; exact ⟨Pieces.empty _,rfl⟩
  | cons a T ih =>
    intro hs hp
    obtain ⟨ht,hp⟩ := List.pairwise_cons.mp hp
    obtain ⟨hr,he⟩ := ih (fun _ hx => hs _ (List.mem_cons_of_mem _ hx)) hp
    have ha := h.spec _ (hs a (by simp))
    have hl := h.large
    have hx : a.1 < a.2 := by omega
    have hj := (hd.range _ ha.2.1).2
    have hu : a.2 ≤ V.length := by omega
    rw [List.map_cons]
    constructor
    · apply hr.prepend (hf.portion_sub _ hu) (hf.portion_live hx hu)
      intro x hv hw
      obtain ⟨B,hm,hn⟩ := List.mem_flatten.mp hw
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      have hy := (hd.range _ (h.spec _ (hs b (List.mem_cons_of_mem _ hb))).1).2
      exact (in_portion.mp hn).2
        (hf.nested _ _ (ht b hb) (by omega) _ (in_portion.mp hv).1)
    · have ha := hf.portion_size (Nat.le_of_lt hx) hu
      rw [List.flatten_cons,List.length_append,he]
      simp only [cutTile,spanMass,List.map_cons,List.sum_cons]
      omega
end ConstrainedForest
