import PTAfterOffers
import PTTreeChoices
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Only one or two requests can lead to a nonempty primary law. In the other cases the full fold has empty support, including when its argument is long. -/
open Instance.TrailSystem Planar Strata Kruskal BSet Law
set_option maxHeartbeats 0
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (j : Nat) (S : Choice I)

def pairOffer (o : Rise I.n) :=
  (H.endLaw d M L a j S o (H.nearHead d M L a j S o) true).combine
    (H.endLaw d M L a j S o (H.nearMate d M L a j S o) false)
    (topMove (H.nearHead d M L a j S o))

def package {α : Type} (slots : List α) (used wanted : α → Book I.n)
    (sideAt : α → Branch I.n → I.Cut) (law : α → Law (Move I)) (blank : Move I) :
    Trades I α := ⟨slots,used,wanted,sideAt,law,blank⟩

pt_derive package
def joint : Trades I (Rise I.n) :=
  package (I:=I) (H.nearPosts d M L a j S)
    (fun o => [H.nearHead d M L a j S o,H.nearMate d M L a j S o])
    (H.stops d M L a j S)
    (fun o => H.outerUnion d M L a j S o (H.nearHead d M L a j S o))
    (pairOffer H d M L a j S) (zeroMove M)

pt_derive pairOffer
pt_derive joint
theorem joint_eq : joint H d M L a j S = H.rootMoves d M L a j S := rfl
pt_via Instance.TrailSystem.rootMoves using joint_eq

variable (r : Branch I.n)
def insertOne (σ : Rise I.n → Bool) (o : Rise I.n) (u : Law (Move I)) :=
  let v := H.mate d M L a j o r
  (H.endLaw d M L a j S o v (!(σ o))).combine u (enroll v)
pt_derive insertOne

def twoAtMost {α β : Type} (f : α → Law β → Law β) (m : Law β) (xs : List α) : Law β :=
  match xs with
  | [o] => f o m
  | [o,t] => f o (f t m)
  | _ => []
pt_derive twoAtMost

theorem empty_combine {α β γ : Type} (m : Law α) (g : α → β → γ) :
    m.combine [] g = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro i _
  rfl

theorem no_operation (σ : Rise I.n → Bool) (xs : List (Rise I.n)) :
    H.supplement d M L a j S r σ [] xs = [] := by
  unfold supplement
  induction xs with
  | nil => rfl
  | cons o xs ih =>
    rw [List.foldr_cons,ih]
    exact empty_combine _ _

def shortTeam :=
  twoAtMost (insertOne H d M L a j S r (H.pickEnds d M L a j S r))
    (H.principalLaw d M L a j S r) (H.inbox d M L a j S r)

theorem shortTeam_eq : shortTeam H d M L a j S r = H.teamLaw d M L a j S r := by
  unfold teamLaw shortTeam principalLaw
  generalize H.inbox d M L a j S r = xs
  match xs with
  | [] => rfl
  | [_] => rfl
  | [_,_] => rfl
  | o::t::v::ys => exact (no_operation H d M L a j S r _ (o::t::v::ys)).symm

pt_derive shortTeam
pt_via Instance.TrailSystem.teamLaw using shortTeam_eq
pt_derive Instance.TrailSystem.farMoves

pt_derive Instance.TrailSystem.firstPlan
pt_derive Instance.TrailSystem.firstRegions
pt_derive Instance.TrailSystem.firstFlags
pt_derive Instance.TrailSystem.firstSources
pt_derive Instance.TrailSystem.firstUndo
pt_derive Instance.TrailSystem.firstSurvives
pt_derive Instance.TrailSystem.compactFirst
pt_derive Instance.TrailSystem.firstFinal
pt_derive Instance.TrailSystem.mixed
pt_derive Instance.TrailSystem.secondActive
pt_derive Instance.TrailSystem.preparedBook
pt_derive Instance.TrailSystem.ordinaryFlag
pt_derive Instance.TrailSystem.firstStage
pt_derive Instance.TrailSystem.firstRows
pt_derive Instance.TrailSystem.roundRows
end ConstrainedForest.PT
