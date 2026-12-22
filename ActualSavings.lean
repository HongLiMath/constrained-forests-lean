import TrialDetach
/-! Expected earned prices and the cost of the selected realizable forest. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (q : Branch I.n)

def earnedProb (m : Branch I.n → Law (Draw I)) := (m q).mean fun x =>
  ind x.armed * permits L q (fun _ y => quiet q x.free y.full) m

def earned (m : Branch I.n → Law (Draw I)) :=
  rs L (fun q => q.p*earnedProb L q m)

def sticker (x : Draw I) := rs x.full (Link.ticket H d)

structure Offers (m : Branch I.n → Law (Draw I)) : Prop where
  valid : ∀ q ∈ L, (m q).Valid
  allowed : ∀ q ∈ L, ∀ x, (m q).Occurs x → x.possible H d M q

variable {H d M L q} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {x : Draw I} {xs es : List (Link I)} {P : Position I} {v : Assignment I}
    {m : Branch I.n → Law (Draw I)} {y : I.Point}

theorem objective_eq (H : I.TrailSystem) (d : Table I.n)
    (L : Book I.n) (m : Branch I.n → Law (Draw I)) :
    (H.rewards d).objective L m = rs L (fun q => (m q).mean (H.sticker d)) - earned L m := by
  rw [earned,←rs_sub]
  apply rs_congr
  intro q _
  rw [Payoff.term,mean_sub,earnedProb,←mean_smul]
  apply congrArg ((m q).mean (H.sticker d) - ·)
  apply mean_on
  intro x _
  exact Rat.mul_assoc _ _ _

namespace Offers
variable (o : H.Offers d M L m) (hd : L.Nodup)
include o
theorem prob_nn (hq : q ∈ L) : 0 ≤ earnedProb L q m := by
  apply (o.valid _ hq).lower
  intro x _
  apply Rat.mul_nonneg (ind_nonneg _)
  unfold permits
  suffices ∀ S, InSet L S → 0 ≤ mult S (fun r =>
      if r=q then 1 else (m r).event (fun y => quiet q x.val.free y.full)) from
    this L (fun _ hx => hx)
  intro S
  induction S with
  | nil => intro _; exact (by decide +kernel : (0:Rat) ≤ 1)
  | cons r S ih =>
    intro hi
    rw [mult]
    apply Rat.mul_nonneg _ (ih (fun _ hx => hi _ (List.mem_cons_of_mem _ hx)))
    split
    · exact (by decide +kernel : (0:Rat) ≤ 1)
    · exact (o.valid r (hi _ List.mem_cons_self)).lower (fun _ _ => ind_nonneg _)

include hd
theorem selected : H.SoundDraws d M L (H.assign d L m) :=
  fun q hq => o.allowed _ hq _ (((H.rewards d).choice hd o.valid (Draw.plain [])).1 q hq)

theorem price : rs (H.discounted d L m) (Link.length H d)+earned L m ≤
    rs L (fun q => (m q).mean (H.sticker d)) := by
  have ht := ((H.rewards d).choice hd o.valid (Draw.plain [])).2
  rw [objective_eq] at ht
  have hs : rs (H.discounted d L m) (Link.length H d) ≤
      rs L (H.rewards d |>.actual L (H.assign d L m)) := by
    rw [discounted,acceptedLinks,rs_flat]
    exact rs_mono fun _ hq => accepted_bill (o.selected hd _ hq)
  exact (show ∀ a b c e : Rat, a ≤ b → b ≤ c-e → a+e ≤ c by intros; grind) _ _ _ _ hs ht
end Offers
end ConstrainedForest.Instance.TrailSystem
