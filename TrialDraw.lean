import VetoChoice
/-! A labelled tree shape specifies one optional zero piece and the edges left after its release. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (q : Branch I.n)

deriving instance DecidableEq for ConstrainedForest.Strata.Branch

structure Draw (I : Instance) where
  full : List (Link I)
  free : Position I
  kept : List (Link I)

abbrev Assignment (I : Instance) := Branch I.n → Draw I

def quiet (q : Branch I.n) (P : Position I) (xs : List (Link I)) : Bool :=
  !(P.any (attached xs q))

namespace Draw
def plain (xs : List (Link I)) : Draw I := ⟨xs,[],xs⟩
def armed (x : Draw I) := !x.free.isEmpty
def possible (x : Draw I) : Prop :=
  InSet (H.localList d M q) x.full ∧ Joins q.kids (kidGraph q.kids x.full) ∧
    (x.armed = true →
      Grouping q.kids (leftover q.kids [x.free] :: [x.free]) ∧
      I.f (unite x.free) = false ∧ InSet x.full x.kept ∧
      (∀ P ∈ leftover q.kids [x.free] :: [x.free], Joins P (kidGraph P x.kept)) ∧
      rs x.kept (Link.ticket H d)+q.p ≤ rs x.full (Link.ticket H d))
end Draw

def rewards : Payoff (Branch I.n) (Draw I) where
  cost _ x := rs x.full (Link.ticket H d)
  gain r x := r.p*ind x.armed
  allows r x _ t := quiet r x.free t.full

def succeeds (v : Assignment I) :=
  (v q).armed && (H.rewards d).ok L v q

def accepted (v : Assignment I) :=
  if H.succeeds d L q v then (v q).kept else (v q).full

def acceptedLinks (v : Assignment I) := L.flatMap fun r => H.accepted d L r v
def assign (m : Branch I.n → Law (Draw I)) :=
  (H.rewards d).choose L m (Draw.plain [])
def discounted (m : Branch I.n → Law (Draw I)) :=
  H.acceptedLinks d L (H.assign d L m)

variable {H d M L q} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {x : Draw I} {xs es : List (Link I)} {P : Position I} {v : Assignment I}
    {m : Branch I.n → Law (Draw I)} {y : I.Point}

theorem quiet_iff : quiet q P xs = true ↔ ∀ A ∈ P, attached xs q A = false := by
  simp [quiet]
end ConstrainedForest.Instance.TrailSystem
