import ChainBoundary
/-! Partition the surviving regular slots into maximal simple paths.
Every surviving directed four-vertex path has a one-sided position. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
def strands := FG.chains (H.positions d M xs q N) (H.slotTree d M xs q N)
  (H.chainSlots d M xs q N)
def lostSlots := missing (H.positions d M xs q N) (H.chainSlots d M xs q N)
def strandCount : Rat := (H.strands d M xs q N).length
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}

variable {R : List (Position I)}
theorem chain_slot : P ∈ H.chainSlots d M xs q N ↔ P ∈ H.positions d M xs q N ∧
    H.midway d M xs q N P = true ∧ P ∉ (H.runs d M xs q N).flatten := by
  simp [chainSlots]

theorem chain_regular (hp : P ∈ H.chainSlots d M xs q N) :
    H.soundSlot d M xs q N P = true :=
  (FG.interior_iff.mp (chain_slot.mp hp).2.1).1

theorem no_four (h4 : R.length = 4) (hs : Subfamily (H.chainSlots d M xs q N) R)
    (ht : follows (H.slotTree d M xs q N) R = true) :
    ∃ P ∈ R, H.twoSided d M xs q N P = false := by
  apply Classical.byContradiction
  intro hn
  have hh : Subfamily (H.runSlots d M xs q N) R := by
    refine ⟨hs.unique,?_⟩
    intro P hp
    obtain ⟨hm,he,_⟩ := chain_slot.mp (hs.incl _ hp)
    refine run_slot.mpr ⟨hm,he,?_⟩
    cases he' : H.twoSided d M xs q N P with
    | true => rfl
    | false => exact False.elim (hn ⟨P,hp,he'⟩)
  obtain ⟨P,hp,hu⟩ := (H.run_pack d M xs q N).maximal _ (path4_iff.mpr ⟨h4,hh,ht⟩)
  exact (chain_slot.mp (hs.incl _ hp)).2.2 hu

theorem runs_length (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I) :
    ((H.runs d M xs q N).flatten.length:Rat) = 4*((H.runs d M xs q N).length:Rat) := by
  rw [length_flatten_as_sum]
  have ht : ∀ R ∈ H.runs d M xs q N, (R.length:Rat) = 4 :=
    fun _ hr => by rw [(on_run hr).1]; rfl
  rw [rs_congr ht,rs_const,Rat.mul_comm]
namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn

theorem strand_cover (xs : List (Link I)) :
    PathCover (H.positions d M xs q N) (H.slotTree d M xs q N) (H.chainSlots d M xs q N)
      (H.strands d M xs q N) := by
  have ht := (h.local_max hm hq hn xs).tree
  apply ht.chains_spec (h.fixed_slot hm hq hn xs) (Subfamily.filtered ht.unique _)
  · intro hp
    have hh := (sound_iff.mp (chain_regular hp)).2.2
    simp at hh
  · exact fun _ hp => (sound_iff.mp (chain_regular hp)).1

theorem strands_bound (xs : List (Link I)) :
    H.strandCount d M xs q N ≤ 2*H.lostSlots d M xs q N + (H.leafNumber d M xs q N:Rat) :=
  (h.strand_cover hm hq hn xs).chain_bound (h.local_max hm hq hn xs).tree
    (h.positions_many hm hq hn xs)
end Placed
end ConstrainedForest.Instance.TrailSystem
