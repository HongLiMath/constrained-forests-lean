import FineSides
/-! Directed loss on subdivided legs. Reversing a trail reverses
the order of occurrences as well as the two endpoints of each leg. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Strata
variable {α : Type}
def Leg.back (e : Leg α) : Leg α := ⟨e.y,e.x,e.len⟩
def backtrack (xs : List (Leg α)) := xs.reverse.map Leg.back
def arcLoss (f : α → Rat) (e : Leg α) : Rat := e.len - f e.y + f e.x
def lanes (xs : List (Leg α)) := xs ++ xs.map Leg.back
theorem back_cons (e : Leg α) (xs : List (Leg α)) :
    backtrack (e::xs) = backtrack xs ++ [e.back] := by simp [backtrack]
theorem span_back (xs : List (Leg α)) : span (backtrack xs) = span xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rw [back_cons,span_append,ih,span_cons,span_cons,span_nil,Rat.add_zero,Rat.add_comm]
    rfl
theorem lanes_loss (f : α → Rat) (xs : List (Leg α)) :
    rs (lanes xs) (arcLoss f) = 2*span xs := by
  rw [lanes,rs_append,rs_map,← rs_add,span,← rs_smul]
  apply rs_congr
  intro e _
  dsimp only [arcLoss,Leg.back]
  grind

theorem Walk.retrace {R : Leg α → Prop} {xs : List (Leg α)} {x y : α}
    (h : Walk R x xs y) (hr : ∀ e, R e → R e.back) : Walk R y (backtrack xs) x := by
  induction h with
  | nil => exact .nil _
  | cons he _ ih => rw [back_cons]; exact ih.append (Walk.one (hr _ he))

theorem Walk.loss {R : Leg α → Prop} {xs : List (Leg α)} {x y : α}
    (h : Walk R x xs y) (f : α → Rat) :
    rs xs (arcLoss f) = span xs - f y + f x := by
  have he := h.telescope f
  rw [rs_sub] at he
  unfold arcLoss span
  rw [rs_add,rs_sub]
  grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (j : Key I)
    (b : Bool) (p : Trail I)

def orient := if H.flipTrail d j b p then backtrack (H.parts d p) else H.parts d p
def arrows := if H.green d j p then H.orient d j b p else []
def network := H.G.flatMap (H.arrows d j b) ++ lanes (H.guests d j)
def arcBill := rs (H.arrows d j b p) (arcLoss (H.sideDist d j b))
def dirBill := I.copySize * rs (H.network d j b) (arcLoss (H.sideDist d j b))
def Jdir (chooseSide : Key I → Bool) := rs (H.groups d) fun k => H.dirBill d k (chooseSide k)

theorem dir_identity : H.dirBill d j b =
    I.copySize*(rs H.G (H.arcBill d j b) + 2*span (H.guests d j)) := by
  rw [dirBill,network,rs_append,rs_flat,lanes_loss]
  rfl

variable {H d j p b} {s : LineSeg I} {k : Key I} {y : I.Point}
theorem Fair.back (hs : H.Fair d s) : H.Fair d s.back :=
  ⟨hs.nn,hs.right,hs.left,fun _ ha => (hs.step _ ha).symm⟩
theorem Fair.lips (hs : H.Fair d s) {A : I.Cut} (hm : BSet.sub A H.P) (hl : Live A) :
    depth A (s.y.dist d) ≤ s.len + depth A (s.x.dist d) := by
  obtain ⟨a,ha,he,_⟩ := nearest hl (s.x.dist d)
  rw [he]
  exact Rat.le_trans (depth_le _ ha) (hs.step a (hm _ ha)).2

namespace Placed
variable (h : H.Placed d y)
include h
theorem orient_walk (hp : p ∈ H.G) (hk : label (I:=I) p = some k) (j : Key I) (b : Bool) :
    Walk (H.Fair d) (.site (anchor k (H.flipKey d j b k))) (H.orient d j b p)
      (.site (anchor k (!(H.flipKey d j b k)))) := by
  have hw := (h.reassemble hp hk).weaken (S:=H.Fair d)
    (fun _ hs _ => (h.part_straight hp hs).toFair)
  simp only [orient,flipTrail,hk]
  cases H.flipKey d j b k
  · exact hw
  · exact hw.retrace (fun _ he => he.back)

theorem orient_length (hp : p ∈ H.G) (j : Key I) (b : Bool) :
    span (H.orient d j b p) = H.pathCost p := by
  rw [orient]
  split <;> simp only [span_back,h.parts_length hp]

theorem network_fair (hs : s ∈ H.network d j b) : H.Fair d s := by
  rcases List.mem_append.mp hs with hg | hg
  · obtain ⟨p,hp,hs⟩ := List.mem_flatMap.mp hg
    rw [arrows] at hs
    split at hs
    next he =>
      obtain ⟨k,_,hk⟩ := own_key hp (green_iff.mp he).2.1
      exact (h.orient_walk hp hk j b).each _ hs
    next => contradiction
  · rcases List.mem_append.mp hg with hh | hh
    · exact h.guest_fair hh
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hh
    exact (h.guest_fair ha).back

theorem loss_nn (hj : j ∈ H.groups d) (hs : s ∈ H.network d j b) :
    0 ≤ arcLoss (H.sideDist d j b) s :=
  (show ∀ a b c : Rat, b ≤ a+c → 0 ≤ a-b+c by intros; grind)
    _ _ _ ((h.network_fair hs).lips (H.side_sub d j b) (h.side_live hj b))
end Placed
end Instance.TrailSystem
end ConstrainedForest
