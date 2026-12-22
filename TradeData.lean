import VetoSelection
/-! Proposals record an abstract primary edge for each group, extra equalities, and the actual roads to buy. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open BSet Planar Strata Kruskal Off FG Law
variable {I : Instance} {α : Type}

structure Move (I : Instance) where
  main : Branch I.n → Edge I.Vertex
  extra : Graph I.Vertex
  roads : Graph I.Vertex
  debit : Rat

structure Trades (I : Instance) (α : Type) where
  slots : List α
  used : α → Book I.n
  wanted : α → Book I.n
  sideAt : α → Branch I.n → I.Cut
  law : α → Law (Move I)
  blank : Move I

namespace Trades
variable {H : I.TrailSystem} {d : Table I.n} {M : Engine I} {L : Book I.n} {a : I.Cut → Bool}
    {j : Nat} {q r v w : Branch I.n} {S : Choice I} {s : I.Site} {W C F T : Rat}
    {A : Trades I α} {i k l : α} {m : Move I} {g : α → Option (Move I)}
    {e f : Edge I.Vertex} {X U V Y Z : I.Cut} {ρ : Rat}

variable (A : Trades I α)

def exposed (k : α) (m : Move I) := (A.used k).map m.main ++ m.extra
def clash (i k : α) := (A.used i).any fun r => decide (r ∈ A.used k)
def blocked (i : α) (q : Branch I.n) (k : α) (m : Move I) :=
  A.clash i k || decide (q ∈ A.used k) ||
    (A.exposed k m).any (straddles (A.sideAt i q))
def contest : Law.Offers α (Move I) (Branch I.n) where
  slots := A.slots
  claims := A.wanted
  fee := fun _ m => m.debit
  value := Branch.p
  veto := A.blocked

def pick (g : α → Option (Move I)) (i : α) := (g i).getD A.blank

variable [DecidableEq α]
def active (g : α → Option (Move I)) := A.slots.filter fun i =>
  (g i).isSome && !(A.slots.any (fun k => decide (k≠i) && (g k).isSome && A.clash i k))
def changed (g : α → Option (Move I)) := (A.active g).flatMap A.used
def removed (g : α → Option (Move I)) := A.slots.flatMap (A.contest.saved g)
def eraseList (g : α → Option (Move I)) := A.changed g ++ A.removed g
def paid (g : α → Option (Move I)) := (A.active g).flatMap fun i => (A.pick g i).roads
def extras (g : α → Option (Move I)) := (A.active g).flatMap fun i => (A.pick g i).extra
def fix (ρ : Rat) := A.contest.decideAll ρ A.law

variable {A}

omit [DecidableEq α] in
theorem clash_iff : A.clash i k=true ↔ ∃ r ∈ A.used i, r ∈ A.used k := by
  simp [clash]

omit [DecidableEq α] in
theorem clash_symm : A.clash i k=A.clash k i := by
  apply Bool.eq_iff_iff.mpr
  rw [clash_iff,clash_iff]
  simp only [and_comm]

omit [DecidableEq α] in
theorem clear_iff : A.blocked i q k m=false ↔ A.clash i k=false ∧ q ∉ A.used k ∧
    Stable (A.exposed k m) (A.sideAt i q) := by
  simp only [blocked,Bool.or_eq_false_iff,decide_eq_false_iff_not,and_assoc,
    List.any_eq_false,Stable,straddles]
  simp

end Trades
end ConstrainedForest.Instance.TrailSystem
