import FractionalBoxes
import PositivePairs
/-! Tabulated exact search over half-open horizontal windows. Coordinates need not be distinct. -/
set_option autoImplicit false
namespace ConstrainedForest.Rect
variable {α : Type} (P : List α) (x y : α → Nat) (c w : α → Rat)

abbrev Window := Nat × Nat
abbrev Table (α : Type) := List (Window × List α)
def live (W : Window) (p : α) := decide (W.1 ≤ x p ∧ x p < W.2)
def internal (W : Window) (B : Box) := decide (W.1 ≤ B.left ∧ B.right ≤ W.2)
def before (W : Window) (p : α) : Window := (W.1,x p)
def after (W : Window) (p : α) : Window := (x p+1,W.2)
def ends (n : Nat) := 0::n::(P.map x ++ P.map (fun p => x p+1))
def windows (n : Nat) :=
  (ends P x n).flatMap fun a => (ends P x n).map fun b => (a,b)
def pull : Table α → Window → List α
  | [],_ => []
  | (A,S)::L,W => if W=A then S else pull L W

def Feasible (R : List Box) (W : Window) (S : List α) :=
  (∀ p ∈ S, p ∈ P ∧ live x W p=true) ∧
    ∀ B ∈ R, internal W B=true → ∃ p ∈ S, hit x y B p=true
def meets (R : List Box) (W : Window) (S : List α) :=
  (R.filter (internal W)).all fun B => S.any (hit x y B)
def valid [DecidableEq α] (R : List Box) (W : Window) (S : List α) :=
  (S.all fun p => decide (p ∈ P) && live x W p) && meets x y R W S

def joinAt (F : Table α) (W : Window) (p : α) :=
  p :: (pull F (before x W p) ++ pull F (after x W p))
def options (F : Table α) (W : Window) :=
  [] :: (P.filter (live x W)).map (joinAt x F W)
def optimum [DecidableEq α] (R : List Box) (F : Table α) (W : Window) :=
  (argmin (fun S => rs S c) ((options P x F W).filter (valid P x y R W))).getD []
def table [DecidableEq α] (R : List Box) (n : Nat) : Nat → Table α
  | 0 => []
  | k+1 =>
    let F := table R n k
    (windows P x n).map fun W => (W,optimum P x y c R F W)

variable {P x y c w} {a p : α} {S T : List α} {k n i j : Nat}

variable {R : List Box} {W : Window} {B : Box} {F : Table α}

theorem pull_map {L : List Window} (h : W ∈ L) (f : Window → List α) :
    pull (L.map fun U => (U,f U)) W = f W := by
  induction L with
  | nil => contradiction
  | cons A L ih =>
    rw [List.map_cons,pull]
    split
    · subst W;rfl
    · exact ih ((List.mem_cons.mp h).resolve_left (by grind))

theorem meets_iff :
    meets x y R W S=true ↔ ∀ B ∈ R, internal W B=true → ∃ p ∈ S, hit x y B p=true := by
  simp only [meets,List.all_eq_true,List.mem_filter,List.any_eq_true]
  grind

theorem valid_iff [DecidableEq α] :
    valid P x y R W S=true ↔ Feasible P x y R W S := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_iff,meets_iff,
    Feasible]

theorem cell [DecidableEq α] (h : W ∈ windows P x n) :
    pull (table P x y c R n (k+1)) W = optimum P x y c R (table P x y c R n k) W := by
  rw [table]
  exact pull_map h _
end ConstrainedForest.Rect
