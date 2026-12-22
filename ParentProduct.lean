import SingleSource
/-! The parent's independent draw can be exposed after all other exterior choices. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {m : Branch I.n → Law (Draw I)} {G : FG.Graph I.Cut}
    {b : Law (List (Link I))} {xs es : List (Link I)} {x : Draw I}
    {p w z : Rat} {D : Branch I.n → Book I.n}

theorem split_permits (hd : L.Nodup) (hr : r ∈ L) (hn : r ≠ q)
    (m : Branch I.n → Law (Draw I)) (U : Position I) :
    permits L q (fun _ x => quiet q U x.full) m =
    (outsideLaw (without L r) q m).event (quiet q U) * (m r).event (fun x => quiet q U x.full) := by
  rw [←permit_eq,permits,Law.mult_omit hd hr,if_neg hn];rfl

theorem parent_product (hd : L.Nodup) (hr : r ∈ L) (hn : r ≠ q) :
    earnedProb L q m = (outsideLaw (without L r) q m).mean fun xs =>
      (m r).mean fun x => chance q m (xs++x.full) := by
  let b := outsideLaw (without L r) q m
  let c := b.bind (fun xs => (m r).push (fun x => xs++x.full))
  have he : c.mean (chance q m) =
      b.mean fun xs => (m r).mean fun x => chance q m (xs++x.full) := by
    simp only [c,mean_bind,mean_push]
  rw [←he]
  unfold chance Law.event
  rw [Law.swap]
  apply mean_on
  intro x _
  rw [split_permits hd hr hn]
  have hh : ∀ xs y, ind (works q x (xs++Draw.full y)) =
      ind x.armed*(ind (quiet q x.free xs)*ind (quiet q x.free y.full)) := by
    intro xs y
    rw [works,quiet_append]
    cases x.armed <;> cases quiet q x.free xs <;> simp
  simp only [c,b,Law.event,mean_bind,mean_push,hh,mean_smul,mean_mul]
end ConstrainedForest.Instance.TrailSystem
