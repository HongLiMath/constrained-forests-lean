import PTRecorded
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! The finite table stores only support indices, including for higher-order values. No promise on the behavior of the charge functions is used. -/
open Votes
noncomputable abbrev kAssign {X : Scope} {A B : X.dom → Type} (K : Kind X A) (L : Kind X B) :=
  K.arr (kLaw L)
noncomputable abbrev kCharge {X : Scope} {A B : X.dom → Type} (K : Kind X A) (L : Kind X B) :=
  K.arr ((K.arr L).arr ((kAssign K L).arr (kRat X)))

theorem sweepCost (X : Scope) (A : X.dom → Type) (K : Kind X A) (c : Codec K)
    (B : X.dom → Type) (L : Kind X B)
    (e : ∀ i, DecidableEq (A i))
    (P : ∀ i, Charge (A i) (B i)) (hp : Ok (kCharge K L) P)
    (Q : ∀ i, Charge (A i) (B i)) (hq : Ok (kCharge K L) Q)
    (d : ∀ i, B i) (hd : Ok L d) (s : ∀ i, List (A i)) (hs : Ok K.seq s)
    (f : ∀ i, (A i → Law (B i)) → Rat) (hf : Ok ((kAssign K L).arr (kRat X)) f)
    (m : ∀ i, A i → Law (B i)) (hm : Ok (kAssign K L) m)
    (j : ∀ i, A i) (hj : Ok K j) :
    Ok (kLaw L) (fun i => @Law.sweep (A i) (B i) (e i) (P i) (Q i) (d i)
      (s i) (f i) (m i) (j i)) := by
  let R := (K.pair (kNat X)).seq
  let g := fun i => @Votes.logStep (A i) (B i) (e i) (P i) (Q i) (d i) (f i) (m i)
  have ht : Ok (R.arr (K.arr R)) g := by
    apply Ok.lam2
    intro Y h u hu a ha
    exact Rules.ConstrainedForest.PT.Votes.logStep Y _ (K.pre h) (c.pre h) _ (L.pre h)
      (fun i => e (h i)) (fun i => P (h i)) (hp.weaken h)
      (fun i => Q (h i)) (hq.weaken h) _ (hd.weaken h)
      (fun i => f (h i)) (hf.weaken h) (fun i => m (h i)) (hm.weaken h) u hu a ha
  have hv := Rules.ConstrainedForest.PT.Votes.indices X A K B L m @hm s hs
  have hb := ((FitsOn.mem c hs).pair (FitsOn.mem (Codec.nat X) hv)).seq (.of_read hs.length)
  have hr := hb.foldl (f:=g) hs (Ok.nil _) @ht (by
    intro i u v h
    have hx := @Votes.log_size (A i) (B i) (e i) (P i) (Q i) (d i) (f i) (m i) (s i) u
      (by rw [h]; exact fun _ h => List.mem_append.mpr (.inl h))
    exact ⟨Nat.le_trans hx.1 (by rw [h,List.length_append]; omega),hx.2⟩)
  have hx := Rules.ConstrainedForest.PT.Votes.decode X A K B L d hd m @hm _ hr
  have hu := Rules.ConstrainedForest.PT.Votes.current X A K c B L e m @hm _ hx j hj
  exact hu.congr fun i =>
    congrFun (@Votes.log_eq (A i) (B i) (e i) (P i) (Q i) (d i) (f i) (m i) (s i)) (j i)

abbrev Rules.ConstrainedForest.Law.sweep := sweepCost
theorem lockViaSweep {α β : Type} [DecidableEq α] (f : (α → Law β) → Rat) (d : β)
    (m : α → Law β) (s : List α) :
    Law.sweep (fun _ _ _ => 0) (fun _ _ _ => 0) d s f m = Law.lock f d m s :=
  Votes.lock_eq d f m s

set_option maxHeartbeats 0
pt_via Law.lock using lockViaSweep
pt_derive Law.complete
pt_derive Law.solution
pt_derive Law.Payoff.choose
pt_derive Law.HitPlan.choose
pt_derive Law.Offers.decideAll
#print axioms Rules.ConstrainedForest.Law.complete
end ConstrainedForest.PT
