import RunSafety
/-! Eligible two-sided positions, a maximal packing of four-position
runs, and the associated releases. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
variable {α : Type} [DecidableEq α] (V : List α) (T : Graph α) (p : α → Bool)
def interior (v : α) := p v && !(nextTo V T (fun x => !p x) v)
variable {V T p} {v : α}
theorem interior_iff : interior V T p v = true ↔
    p v = true ∧ ∀ x ∈ V, Adj T v x → p x = true := by
  simp only [interior,nextTo,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false]
  simp
end ConstrainedForest.FG

namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
def cheapGraph := kidGraph q.kids (H.cheapLocal d M q)
def midway := FG.interior (H.positions d M xs q N) (H.slotTree d M xs q N)
  (H.soundSlot d M xs q N)
def twoSided := bilateral (H.positions d M xs q N) (H.slotTree d M xs q N)
  (H.cheapGraph d M q)
def runSlots := (H.positions d M xs q N).filter (fun P =>
  H.midway d M xs q N P && H.twoSided d M xs q N P)
def runs := packing4 (H.runSlots d M xs q N) (H.slotTree d M xs q N)
def splice : Position I → Position I
  | [_,_,a,b,c,d',_,_] => release I a (picked (H.cheapGraph d M q) a b c d')
  | _ => []
def runPieces := ((H.runs d M xs q N).map List.flatten).map (H.splice d M q)
def chainSlots := (H.positions d M xs q N).filter (fun P =>
  H.midway d M xs q N P && decide (P ∉ (H.runs d M xs q N).flatten))

variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {R : List (Position I)}
theorem sound_iff : H.soundSlot d M xs q N P = true ↔
    FG.degree (H.slotTree d M xs q N) P = 2 ∧
    (∀ Q ∈ H.positions d M xs q N, P ≠ Q → Adj (H.skeleton d M xs q N) P Q →
      Adj (H.slotTree d M xs q N) P Q) ∧ P.length=2 := by
  simp [soundSlot,regular_iff,and_assoc]

theorem run_slot : P ∈ H.runSlots d M xs q N ↔ P ∈ H.positions d M xs q N ∧
    H.midway d M xs q N P = true ∧ H.twoSided d M xs q N P = true := by
  simp [runSlots]

theorem run_regular (hp : P ∈ H.runSlots d M xs q N) :
    FG.degree (H.slotTree d M xs q N) P = 2 ∧ P.length=2 := by
  have hr := sound_iff.mp (FG.interior_iff.mp (run_slot.mp hp).2.1).1
  exact ⟨hr.1,hr.2.2⟩

theorem run_reaches (hp : P ∈ H.runSlots d M xs q N)
    (hq : Q ∈ H.runSlots d M xs q N) (he : Adj (H.slotTree d M xs q N) P Q) :
    reaches (H.cheapGraph d M q) P Q = true :=
  bilateral_iff.mp (run_slot.mp hp).2.2 Q (run_slot.mp hq).1 he

theorem run_pack (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I) :
    ConstrainedForest.Packing (H.runSlots d M xs q N) (paths4 (H.runSlots d M xs q N)
      (H.slotTree d M xs q N)) (H.runs d M xs q N) := four_packed _ _

theorem on_run (hr : R ∈ H.runs d M xs q N) : R.length=4 ∧
    Subfamily (H.runSlots d M xs q N) R ∧ follows (H.slotTree d M xs q N) R = true :=
  path4_iff.mp ((H.run_pack d M xs q N).selected _ hr)
end ConstrainedForest.Instance.TrailSystem
