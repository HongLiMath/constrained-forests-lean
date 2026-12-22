import SlotEscape
/-! Certificates for local releases. Pieces consist entirely of unmarked
children. The first child and all attachments survive in the complement. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
structure ReleasePlan (Z : List (Position I)) : Prop where
  parts : Pieces q.kids Z
  free : ∀ P ∈ Z, InSet (H.unmarked d M xs q) P
  zero : ∀ P ∈ Z, I.f (unite P) = false
  joins : ∀ P ∈ Z, Joins P (H.availableGraph d M q)
  rest : Joins (leftover q.kids Z) (H.availableGraph d M q)

variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {Z : List (Position I)}
namespace ReleasePlan
variable (r : H.ReleasePlan d M xs q Z)
include r
theorem kept (ha : A ∈ q.kids) (hf : A ∉ H.unmarked d M xs q) :
    A ∈ leftover q.kids Z := by
  refine mem_leftover.mpr ⟨ha,?_⟩
  intro he
  obtain ⟨P,hp,hA⟩ := List.mem_flatten.mp he
  exact hf (r.free _ hp _ hA)

theorem fixed (hl : q.Legal) : q.firstKid ∈ leftover q.kids Z :=
  r.kept hl.first_mem (fun ha => (eligible_properties ha).2.2.1 rfl)
theorem plugged (ha : A ∈ q.kids) (he : attached xs q A = true) :
    A ∈ leftover q.kids Z :=
  r.kept ha (fun hx => Bool.noConfusion ((eligible_properties hx).1.symm.trans he))

theorem partition (hl : q.Legal) : Grouping q.kids (leftover q.kids Z :: Z) :=
  r.parts.finish hl.unique (r.fixed hl)
theorem connected (hp : P ∈ leftover q.kids Z :: Z) :
    Joins P (H.availableGraph d M q) := by
  rcases List.mem_cons.mp hp with rfl|he
  · exact r.rest
  · exact r.joins _ he
end ReleasePlan

theorem Priced.no_release (h : H.Priced d) (hq : q ∈ H.book d) (M : Engine I)
    (xs : List (Link I)) : H.ReleasePlan d M xs q [] := by
  refine ⟨⟨by simp,by simp,by simp,by simp⟩,by simp,by simp,by simp,?_⟩
  rw [leftover,List.filter_eq_self.mpr (by simp)]
  exact h.allowed_joins hq M

theorem release_sub (hd : A ≠ C) : Subfamily [A,C] (release I A C) ∧
    (∃ a, a ∈ release I A C) := by
  unfold release
  split
  · exact ⟨⟨by simp [hd],fun _ h => h⟩,A,by simp⟩
  · split <;> refine ⟨⟨by simp,?_⟩,by simp⟩ <;> simp [InSet]

theorem release_connected {G : FG.Graph I.Cut} (he : Adj G A C) :
    Joins (release I A C) G := by
  unfold release
  split
  · exact he.joins
  · split <;> exact single_joins _ _
end ConstrainedForest.Instance.TrailSystem
