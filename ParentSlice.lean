import SliceWitness
/-! Pass cut information up one merger. A detached zero part may
reverse its color. Only the remainder exports the parent's color. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
structure Detach (Z : List (Position I)) : Prop where
  partition : Grouping q.kids (leftover q.kids Z :: Z)
  zero : ∀ P ∈ Z, I.f (unite P) = false
  plugged : ∀ A ∈ q.kids, attached xs q A = true → A ∈ leftover q.kids Z
  joined : ∀ P ∈ leftover q.kids Z :: Z, Joins P (kidGraph P xs)
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}

variable {X : I.Cut} {Z : List (Position I)} {c : BSet I.Cut} {es : List (Link I)}

theorem ReleasePlan.detach (h : H.ReleasePlan d M xs q Z)
    (hf : H.LocalForest d M q Z es) (hl : q.Legal) (hu : InSet xs es) : Detach xs q Z := by
  refine ⟨h.partition hl,h.zero,fun _ ha => h.plugged ha,?_⟩
  intro P hp
  apply (hf.connected _ hp).add_edges
  intro A _ B _ he
  obtain ⟨ha,hb,hd,i,hi,hx,hy⟩ := kid_adj.mp he
  exact kid_adj.mpr ⟨ha,hb,hd,i,hu _ hi,hx,hy⟩

theorem Detach.slice (h : Detach xs q Z) (hl : q.Legal)
    (hs : ∀ A ∈ q.kids, Slice xs X A (c A)) :
    Slice xs X q.top ((leftover q.kids Z).any c) := by
  let W := leftover q.kids Z
  have hu : ∀ P ∈ W::Z, ∀ A ∈ P, Slice xs X A (c A) :=
    fun _ hp _ ha => hs _ ((h.partition.within _ hp).incl _ ha)
  have hc : ∀ P ∈ W::Z, Constant P c :=
    fun _ hp => constant_on_piece (h.joined _ hp) (fun _ hi => hi) (hu _ hp)
  constructor
  · apply I.proper.list_slices (hl.grouping h.partition)
    intro B hb
    obtain ⟨P,hp,rfl⟩ := List.mem_map.mp hb
    have hz := combine_slices (hl.limit (h.partition.within _ hp)) (hu _ hp) (hc _ hp)
    rcases List.mem_cons.mp hp with rfl|he
    · exact hz
    · exact I.proper.flip_slice (h.zero _ he) hz
  · intro i hi he
    obtain ⟨A,ha,hx⟩ := Link.child_entry hl he
    have ha' := h.plugged _ ha (List.any_eq_true.mpr
      ⟨i,hi,Bool.and_eq_true _ _ |>.mpr ⟨he,hx⟩⟩)
    exact ((hs _ ha).contacts i hi hx).trans ((hc W List.mem_cons_self).label ha').symm

theorem Detach.parent (h : Detach xs q Z) (hl : q.Legal)
    (hs : ∀ A ∈ q.kids, ∃ b, Slice xs X A b) : ∃ b, Slice xs X q.top b := by
  classical
  let c : BSet I.Cut := fun A => if Slice xs X A true then true else false
  refine ⟨_,h.slice (c:=c) hl ?_⟩
  intro A ha
  dsimp only [c]
  split
  · assumption
  next he =>
    obtain ⟨(_|_),hh⟩ := hs A ha
    · exact hh
    · contradiction
end ConstrainedForest.Instance.TrailSystem
