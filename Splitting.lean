import Copies
/-! Local connectivity version of one admissible split.
Loops are inert. Marks are edge names, repeated once for each copy. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet
namespace Off
abbrev Node (n : Nat) := Option (Fin n)
structure Wire (n m : Nat) where
  src : Node n
  dst : Node n
  marks : List (Fin m)
abbrev Net (n m : Nat) := List (Wire n m)
structure Pairing (n m : Nat) where
  u : Wire n m
  v : Wire n m
  rest : Net n m

variable {n m : Nat}
def Wire.hit (X : BSet (Node n)) (p : Wire n m) : Rat := ind (X p.src != X p.dst)
def size (G : Net n m) (X : BSet (Node n)) := rs G (Wire.hit X)
def Euler (G : Net n m) : Prop := ∀ X, ∃ k : Int, size G X = 2*(k:Rat)
def Wire.rev (p : Wire n m) : Wire n m := ⟨p.dst,p.src,p.marks.reverse⟩
def Wire.orients (p q : Wire n m) : Prop := q = p ∨ q = p.rev
def Wire.join (p q : Wire n m) : Wire n m := ⟨p.src,q.dst,p.marks ++ q.marks⟩
def Pairing.next (d : Pairing n m) := d.u.join d.v :: d.rest

def Present (G : Net n m) (x : Node n) : Prop :=
  ∃ p ∈ G, p.src ≠ p.dst ∧ (p.src = x ∨ p.dst = x)

def Preserves (G H : Net n m) (T : BSet (Node n)) : Prop :=
  ∀ a b, T a = true → T b = true →
    ∀ X : BSet (Node n), X a ≠ X b → ∃ Y : BSet (Node n), Y a ≠ Y b ∧ size G Y ≤ size H X

structure Admissible (G : Net n m) (x : Node n) (d : Pairing n m) : Prop where
  edges : ∃ a b, G.Perm (a::b::d.rest) ∧ d.u.orients a ∧ d.v.orients b
  center : d.u.dst = x ∧ d.v.src = x
  proper : d.u.src ≠ x ∧ d.v.dst ≠ x
  connectivity : Preserves G d.next (fun a => decide (a ≠ x))

abbrev SplitOne := {n m : Nat} → Net n m → Node n → Pairing n m

/-- External one-step result of Mader in the even-cut case. The local
mincut condition is stated by comparison of separating cuts. -/
def Mader (split : SplitOne) : Prop := ∀ {n m : Nat} (G : Net n m) (x : Node n),
  Euler G → Present G x → Admissible G x (split G x)

theorem perm_rs {α : Type} {xs ys : List α} (h : xs.Perm ys) (f : α → Rat) :
    rs xs f = rs ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [rs_cons,rs_cons,ih]
  | swap => simp only [rs_cons]; grind
  | trans _ _ i j => exact i.trans j

theorem Wire.rev_hit (p : Wire n m) (X : BSet (Node n)) :
    Wire.hit X p.rev = Wire.hit X p := by
  unfold hit rev
  exact congrArg ind (by simp [bne_comm])

theorem Wire.oriented_hit {p q : Wire n m} (ho : p.orients q) (X : BSet (Node n)) :
    Wire.hit X q = Wire.hit X p := by
  rcases ho with rfl | rfl
  · rfl
  · exact p.rev_hit X

theorem hit_step (a b c : Bool) :
    ind (a != b)+ind (b != c) = ind (a != c) ∨
    ind (a != b)+ind (b != c) = ind (a != c)+2 := by
  cases a <;> cases b <;> cases c <;> decide +kernel

namespace Admissible
variable {G : Net n m} {x : Node n} {d : Pairing n m} (h : Admissible G x d)
include h
theorem shorter : d.next.length + 1 = G.length := by
  obtain ⟨a,b,hp,_⟩ := h.edges
  rw [hp.length_eq]
  rfl

theorem difference (X : BSet (Node n)) :
    size G X = size d.next X ∨ size G X = size d.next X + 2 := by
  obtain ⟨a,b,hp,ha,hb⟩ := h.edges
  unfold size Pairing.next
  rw [perm_rs hp,rs_cons,rs_cons,rs_cons,Wire.oriented_hit ha,Wire.oriented_hit hb]
  simp only [Wire.hit,Wire.join,h.center.1,h.center.2]
  have := hit_step (X d.u.src) (X x) (X d.v.dst)
  grind

theorem even (he : Euler G) : Euler d.next := by
  intro X
  obtain ⟨k,hk⟩ := he X
  rcases h.difference X with h1 | h1
  · exact ⟨k,h1.symm.trans hk⟩
  · refine ⟨k-1,?_⟩
    rw [Rat.intCast_sub,Rat.intCast_one]
    grind

theorem preserves {T : BSet (Node n)} (hx : T x = false) : Preserves G d.next T := by
  intro a b ha hb
  exact h.connectivity a b (decide_eq_true (by intro e; rw [e,hx] at ha; contradiction))
    (decide_eq_true (by intro e; rw [e,hx] at hb; contradiction))

end Admissible
end Off
end ConstrainedForest
