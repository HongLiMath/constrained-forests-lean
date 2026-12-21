import CutOracle
/-! Minimizing the terminal trace of a small cut. Each attempted shrink
uses one pinned minimum cut, fixing a retained and an excluded terminal. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

abbrev Vertex := Fin I.n
def terminalsIn (S : I.Cut) : I.Cut := cap S (Proper.terminal I.f)

@[simp] theorem trace_in (S : I.Cut) (v : I.Vertex) :
    I.terminalsIn S v = true ↔ S v = true ∧ Proper.terminal I.f v = true := by
  simp [terminalsIn,cap]

def live (S : I.Cut) : Prop := ∃ v, I.terminalsIn S v = true

def pins (A B X : I.Cut) : Prop := sub A X ∧ disj B X
abbrev PinCut := I.Cut → I.Cut → I.Cut

/-- This is exactly an ordinary minimum cut with two pinned sides.
No terminal, properness or approximation condition is included. -/
def MinPins (y : I.Point) (cut : I.PinCut) : Prop :=
  ∀ A B X, I.pins A B X → I.pins A B (cut A B) ∧ I.capY y (cut A B) ≤ I.capY y X

def shrink (U V : I.Cut) : Prop :=
  I.live V ∧ sub (I.terminalsIn V) (I.terminalsIn U) ∧
    ∃ b, I.terminalsIn U b = true ∧ I.terminalsIn V b = false

def canShrink (U V : I.Cut) : Bool :=
  let vs := List.finRange I.n
  vs.any (I.terminalsIn V) &&
  vs.all (fun v => !I.terminalsIn V v || I.terminalsIn U v) &&
  vs.any (fun b => I.terminalsIn U b && !I.terminalsIn V b)

theorem shrink_iff (U V : I.Cut) : I.canShrink U V = true ↔ I.shrink U V := by
  simp only [canShrink,List.any_eq_true,List.all_eq_true,Bool.and_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',mem_all,true_and,true_implies]
  unfold shrink live sub
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    refine ⟨h₁,?_,h₃⟩
    intro v hv
    have := h₂ v
    grind
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨⟨h₁,?_⟩,h₃⟩
    intro v
    have := h₂ v
    cases hv : I.terminalsIn V v <;> grind

theorem shrink_card {U V : I.Cut} (h : I.shrink U V) :
    card (I.terminalsIn V) < card (I.terminalsIn U) := by
  obtain ⟨_,hs,b,hb,hb'⟩ := h
  apply Nat.lt_of_not_ge
  intro hle
  have := card_reverse hs hle b hb
  grind

def forbidden (U : I.Cut) (b : I.Vertex) : I.Cut :=
  fun v => Proper.terminal I.f v && (!(U v) || (v == b))

def proposals (cut : I.PinCut) (U : I.Cut) : List I.Cut :=
  (List.finRange I.n).flatMap (fun a =>
    (List.finRange I.n).map (fun b => cut (Proper.singleton a) (I.forbidden U b)))

theorem proposal_mem (cut : I.PinCut) (U : I.Cut) (a b : I.Vertex) :
    cut (Proper.singleton a) (I.forbidden U b) ∈ I.proposals cut U :=
  List.mem_flatMap.mpr ⟨a,mem_all a,List.mem_map.mpr ⟨b,mem_all b,rfl⟩⟩

theorem proposal_count (cut : I.PinCut) (U : I.Cut) :
    (I.proposals cut U).length = I.n*I.n := by
  have len : ∀ xs : List I.Vertex,
      (xs.flatMap (fun a => (List.finRange I.n).map
        (fun b => cut (Proper.singleton a) (I.forbidden U b)))).length = xs.length*I.n := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_finRange,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  unfold proposals
  rw [len,List.length_finRange]

theorem proposal_complete {U V : I.Cut} (h : I.shrink U V)
    {y : I.Point} {cut : I.PinCut} (hm : I.MinPins y cut) :
    ∃ X ∈ I.proposals cut U, I.shrink U X ∧ I.capY y X ≤ I.capY y V := by
  obtain ⟨⟨a,ha⟩,hsub,b,hb,hb'⟩ := h
  obtain ⟨hav,hat⟩ := (I.trace_in V a).mp ha
  obtain ⟨_,hbt⟩ := (I.trace_in U b).mp hb
  have pinsV : I.pins (Proper.singleton a) (I.forbidden U b) V := by
    constructor
    · intro x hx
      simp [Proper.singleton] at hx
      rw [hx,hav]
    · intro x hx
      simp [forbidden] at hx
      cases hx' : V x with
      | false => rfl
      | true =>
        have htv := (I.trace_in V x).mpr ⟨hx',hx.1⟩
        have huu := ((I.trace_in U x).mp (hsub x htv)).1
        rcases hx.2 with hno | he
        · grind
        · subst x; grind
  let X := cut (Proper.singleton a) (I.forbidden U b)
  obtain ⟨hp,hcost⟩ := hm _ _ _ pinsV
  have hp' : I.pins (Proper.singleton a) (I.forbidden U b) X := hp
  refine ⟨X,I.proposal_mem cut U a b,⟨?_,?_,?_⟩,hcost⟩
  · exact ⟨a,(I.trace_in X a).mpr ⟨hp'.1 a (by simp [Proper.singleton]),hat⟩⟩
  · intro x hx
    obtain ⟨hx,hxt⟩ := (I.trace_in X x).mp hx
    apply (I.trace_in U x).mpr
    refine ⟨?_,hxt⟩
    cases hu : U x with
    | true => rfl
    | false =>
      have := hp'.2 x (by simp [forbidden,hxt,hu])
      grind
  · have hx := hp'.2 b (by simp [forbidden,hbt])
    exact ⟨b,hb,by simp [terminalsIn,cap,hx]⟩

def improve (y : I.Point) (t : Rat) (cut : I.PinCut) (U : I.Cut) :=
  (I.proposals cut U).find? (fun X => I.canShrink U X && decide (I.capY y X < t))

theorem improve_hit {y : I.Point} {t : Rat} {cut : I.PinCut} {U X : I.Cut}
    (h : I.improve y t cut U = some X) : I.shrink U X ∧ I.capY y X < t := by
  have hh := List.find?_some h
  simpa only [Bool.and_eq_true,decide_eq_true_eq,shrink_iff] using hh

theorem improve_done {y : I.Point} {t : Rat} {cut : I.PinCut} {U : I.Cut}
    (hm : I.MinPins y cut) (h : I.improve y t cut U = none)
    {V : I.Cut} (hv : I.shrink U V) : t ≤ I.capY y V := by
  obtain ⟨X,hX,hsub,hcost⟩ := I.proposal_complete hv hm
  have hh := List.find?_eq_none.mp h X hX
  have hx := (I.shrink_iff U X).mpr hsub
  simp [hx] at hh
  grind

def shrinkLoop (y : I.Point) (t : Rat) (cut : I.PinCut) : Nat → I.Cut → I.Cut
  | 0, U => U
  | k+1, U =>
    match I.improve y t cut U with
    | none => U
    | some X => shrinkLoop y t cut k X

structure SmallTrace (y : I.Point) (t : Rat) (U : I.Cut) : Prop where
  live : I.live U
  small : I.capY y U < t
  irreducible : ∀ V, I.shrink U V → t ≤ I.capY y V

theorem loop_spec {y : I.Point} {t : Rat} {cut : I.PinCut}
    (hm : I.MinPins y cut) (k : Nat) (U : I.Cut) (hu : I.live U)
    (hs : I.capY y U < t) (hk : card (I.terminalsIn U) < k) :
    I.SmallTrace y t (I.shrinkLoop y t cut k U) := by
  induction k generalizing U with
  | zero => omega
  | succ k ih =>
    rw [shrinkLoop]
    cases h : I.improve y t cut U with
    | none => exact ⟨hu,hs,fun _ hv => I.improve_done hm h hv⟩
    | some X =>
      obtain ⟨hx,hcost⟩ := I.improve_hit h
      have hlt := I.shrink_card hx
      exact ih X hx.1 hcost (by omega)

end ConstrainedForest.Instance
