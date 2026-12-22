import RandomUnion
/-! Moving the independent local label outside the law of the external attachments. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (q : Branch I.n)

def externalOne (m : Branch I.n → Law (Draw I)) (r : Branch I.n) : Law (List (Link I)) :=
  if r=q then Law.pure [] else (m r).push Draw.full
def outsideLaw (m : Branch I.n → Law (Draw I)) := gather (externalOne q m) L
def works (x : Draw I) (xs : List (Link I)) :=
  x.armed && quiet q x.free xs
def chance (m : Branch I.n → Law (Draw I)) (xs : List (Link I)) :=
  (m q).event fun x => works q x xs

variable {H d M L q} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {x : Draw I} {xs es : List (Link I)} {P : Position I} {v : Assignment I}
    {m : Branch I.n → Law (Draw I)} {y : I.Point}

theorem quiet_empty (q : Branch I.n) (P : Position I) : quiet q P [] = true := by
  simp [quiet_iff,attached]
theorem quiet_append (q : Branch I.n) (P : Position I) (xs es : List (Link I)) :
    quiet q P (xs++es) = (quiet q P xs && quiet q P es) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,quiet_iff,attached,List.any_append,Bool.or_eq_false_iff]
  grind

theorem exterior_valid (h : ∀ r ∈ L, (m r).Valid) (q : Branch I.n) :
    (outsideLaw L q m).Valid := by
  apply gather_valid
  intro r hr
  rw [externalOne]
  split
  · exact valid_pure _
  · exact (h r hr).push _

theorem permit_eq (L : Book I.n) (q : Branch I.n) (m : Branch I.n → Law (Draw I))
    (P : Position I) : permits L q (fun _ y => quiet q P y.full) m =
      (outsideLaw L q m).event (quiet q P) := by
  rw [outsideLaw,gather_event _ _ (quiet_empty q P) (quiet_append q P)]
  apply mult_congr
  intro r _
  rw [externalOne]
  split
  · simp [Law.event,quiet_empty]
  · simp only [Law.event,mean_push]

theorem probability_eq (L : Book I.n) (q : Branch I.n) (m : Branch I.n → Law (Draw I)) :
    earnedProb L q m = (outsideLaw L q m).mean (chance q m) := by
  unfold chance Law.event
  rw [Law.swap]
  apply mean_on
  intro x _
  rw [permit_eq,Law.event,←mean_smul]
  apply mean_on
  intro U _
  dsimp only [works]
  cases x.armed <;> simp
end ConstrainedForest.Instance.TrailSystem
