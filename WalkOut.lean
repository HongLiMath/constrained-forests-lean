import ReleaseBudget
/-! Follow remaining neighbors from an endpoint of a degree-two
region. The unvisited list strictly shrinks at each step. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
variable {α : Type} [DecidableEq α] (T : Graph α) (U : List α)
def without (v : α) := U.filter (fun x => decide (x ≠ v))
def depart (v : α) := (without U v).find? (fun x => decide (Adj T v x))
def followFrom (T : Graph α) : Nat → List α → α → List α
  | 0,_,_ => []
  | k+1,U,v => v :: match depart T U v with
    | none => []
    | some w => followFrom T k (without U v) w

structure Segment (v : α) (P : List α) : Prop where
  first : ∃ L, P = v::L
  simple : Subfamily U P
  walk : follows T P = true
  closed : ∀ x ∈ P, ∀ y ∈ U, Adj T x y → y ∈ P

variable {T U} {v x y : α} {P : List α}
@[simp] theorem mem_without : x ∈ without U v ↔ x ∈ U ∧ x ≠ v := by simp [without]
theorem without_shorter (hd : U.Nodup) (hv : v ∈ U) : (without U v).length < U.length := by
  have hs : Subfamily U (v::without U v) := by
    refine ⟨List.nodup_cons.mpr ⟨by simp,hd.sublist List.filter_sublist⟩,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|ht
    · exact hv
    · exact (mem_without.mp ht).1
  exact hs.size

theorem depart_some (he : depart T U v = some x) :
    x ∈ without U v ∧ Adj T v x :=
  ⟨List.mem_of_find?_eq_some he,of_decide_eq_true
    (List.find?_some (p:=fun x => decide (Adj T v x)) he)⟩

theorem segment_stop (hv : v ∈ U) (he : depart T U v = none) : Segment T U v [v] := by
  refine ⟨⟨[],rfl⟩,⟨by simp,fun i hi => (List.mem_singleton.mp hi).symm ▸ hv⟩,rfl,?_⟩
  intro i hi j hj h
  rw [List.mem_singleton.mp hi] at h
  by_cases hn : j=v
  · simp [hn]
  · exact False.elim (List.find?_eq_none.mp he j (mem_without.mpr ⟨hj,hn⟩) (decide_eq_true h))

theorem Segment.extend (hv : v ∈ U) (hy : y ∉ U) (hvy : Adj T v y) (hd : degree T v=2)
    (hx : x ∈ without U v) (hvx : Adj T v x) (h : Segment T (without U v) x P) :
    Segment T U v (v::P) := by
  have hu : v ∉ P := fun hp => (mem_without.mp (h.simple.incl _ hp)).2 rfl
  obtain ⟨L,hl⟩ := h.first
  refine ⟨⟨P,rfl⟩,⟨List.nodup_cons.mpr ⟨hu,h.simple.unique⟩,?_⟩,?_,?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hv
    · exact (mem_without.mp (h.simple.incl _ hi)).1
  · have hw := h.walk
    rw [hl] at hw ⊢
    rw [follows,decide_eq_true hvx,hw]; rfl
  · intro i hi j hj he
    rcases List.mem_cons.mp hi with rfl|hp
    · have hn : y ≠ x := fun hh => hy (hh.symm ▸ (mem_without.mp hx).1)
      rcases two_neighbors hd hvy hvx hn he with rfl|rfl
      · contradiction
      · simp [hl]
    · by_cases hn : j=v
      · simp [hn]
      · exact List.mem_cons_of_mem _ (h.closed _ hp j (mem_without.mpr ⟨hj,hn⟩) he)
end ConstrainedForest.FG
