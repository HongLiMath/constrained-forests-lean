import CombinedOffer
/-! Each operation is charged for its groups. Summing an arbitrary nonnegative group weight covers conflicts, new crossings and monetary excess. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open BSet Planar Strata Kruskal Off FG Law
variable {I : Instance} {α : Type}

namespace Trades
variable {H : I.TrailSystem} {d : Table I.n} {M : Engine I} {L : Book I.n} {a : I.Cut → Bool}
    {j : Nat} {q r v w : Branch I.n} {S : Choice I} {s : I.Site} {W C F T : Rat}
    {A : Trades I α} {i k l : α} {m : Move I} {g : α → Option (Move I)}
    {e f : Edge I.Vertex} {X U V Y Z : I.Cut} {ρ : Rat}

def frequency (j : Nat) := (1/1000000)*betaAt j

def signal (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (X : I.Cut) (Q : Book I.n) (r : Branch I.n) :=
  ind (decide (r ∈ Q))+32*H.sourceCut d M r X

def disturbed (A : Trades I α) (X : I.Cut) (k : α) (m : Move I) :=
  (A.exposed k m).any (straddles X)
def chargeAt (A : Trades I α) (i : α) := (A.law i).mean Move.debit
def supply (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (A : Trades I α) (X : I.Cut) (k : α) := rs (A.used k) fun r => H.sourceCut d M r X

structure Measured (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (L : Book I.n)
    (a : I.Cut → Bool) (S : Choice I) (A : Trades I α) (j : Nat) (B : α → Rat) : Prop
    extends Correct H d M L a S A where
  few : ∀ i ∈ A.slots, (A.used i).length ≤ 3
  uses : ∀ p, Nonnegative (H.ordList L a) p →
    rs A.slots (fun i => rs (A.used i) p) ≤ 4*rs (H.ordList L a) p
  degree : ∀ i ∈ A.slots, ∀ q ∈ A.wanted i, H.bar d M (A.sideAt i q) ≤ 5
  crossing : ∀ i ∈ A.slots, ∀ q ∈ A.wanted i, ∀ k ∈ A.slots,
    A.clash i k=false → q ∉ A.used k →
    betaAt j*(A.law k).event (A.disturbed (A.sideAt i q) k) ≤
      32*supply H d M A (A.sideAt i q) k
  expense : ∀ k ∈ A.slots, betaAt j*(A.chargeAt k-B k) ≤ 32*rs (A.used k) (H.sourceJ d M L a)

theorem freq_eq (j : Nat) : 1000000*frequency j=betaAt j := by
  rw [frequency,←Rat.mul_assoc,show (1000000:Rat)*(1/1000000)=1 by decide +kernel,Rat.one_mul]
theorem freq_pos (j : Nat) : 0<frequency j :=
  Rat.mul_pos (by decide +kernel) (beta_pos _)
theorem freq_low (j : Nat) : frequency j<1 :=
  (show ∀ x y : Rat, 1000000*x=y → 4*y≤1 → x<1 by intros;grind) _ _ (freq_eq j) (beta_small j)

theorem signal_nn (h : H.Arena d M s) (X : I.Cut) (Q : Book I.n) (r : Branch I.n) :
    0 ≤ signal H d M X Q r :=
  Rat.add_nonneg (ind_nonneg _) (Rat.mul_nonneg (by decide +kernel) (h.source_nonneg _ _))

end Trades
end ConstrainedForest.Instance.TrailSystem
