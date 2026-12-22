import OptionalDraw
/-! Each proposed deletion has its own veto test, including the condition that its owner has attempted. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
open FG
variable {α β γ : Type} {X Y : List α} {i k : α} {q : γ}
    {m : Law β} {r : α → Law β} {ρ : Rat} {s : α → Option β}

structure Offers (α β γ : Type) where
  slots : List α
  claims : α → List γ
  fee : α → β → Rat
  value : γ → Rat
  veto : α → γ → α → β → Bool

namespace Offers
variable [DecidableEq α] (A : Offers α β γ)
def fails (i : α) (q : γ) (k : α) (a : Option β) :=
  if k=i then a.isNone else offBit (A.veto i q k) a
def wins (s : α → Option β) (i : α) (q : γ) :=
  !(A.slots.any fun k => A.fails i q k (s k))
def saved (s : α → Option β) (i : α) := (A.claims i).filter (A.wins s i)
def credit (m : α → Law (Option β)) (i : α) :=
  rs (A.claims i) fun q => A.value q*miss A.slots (A.fails i q) m
def score (m : α → Law (Option β)) :=
  rs A.slots (fun i => (m i).mean (offValue (A.fee i))) - rs A.slots (A.credit m)
def decideAll (ρ : Rat) (r : α → Law β) :=
  solution A.score none (fun i => thin ρ (r i)) A.slots
variable {A}

theorem won (hi : i ∈ A.slots) (hq : q ∈ A.saved s i) :
    q ∈ A.claims i ∧ (∃ x, s i=some x) ∧
      ∀ k ∈ A.slots, k≠i → ∀ x, s k=some x → A.veto i q k x=false := by
  obtain ⟨ha,hv⟩ := List.mem_filter.mp hq
  have hn : ∀ k ∈ A.slots, A.fails i q k (s k)=false := by
    simpa [wins,List.any_eq_false] using hv
  refine ⟨ha,?_,?_⟩
  · have ht := hn i hi
    cases he : s i <;> simp [fails,he] at ht ⊢
  intro k hk hh x hx
  simpa [fails,hh,hx,offBit] using hn k hk

theorem affine (hd : A.slots.Nodup) : AffineOn A.slots A.score := by
  apply AffineOn.sub
  · exact AffineOn.sum A.slots (F:=fun i m => (m i).mean (offValue (A.fee i)))
      fun i _ => AffineOn.one _ _ _
  apply AffineOn.sum A.slots (F:=fun i m => A.credit m i)
  intro i _
  exact AffineOn.sum _ (F:=fun q m => A.value q*miss A.slots (A.fails i q) m)
    fun _ _ => AffineOn.scale _ (AffineOn.avoidance hd _)

theorem fixed {m : α → Law (Option β)} (he : ∀ i ∈ A.slots, m i=pure (s i)) :
    A.score m=rs A.slots (fun i => offValue (A.fee i) (s i))-
      rs A.slots (fun i => rs (A.saved s i) A.value) := by
  rw [score]
  congr 1
  · exact rs_congr fun _ hi => by rw [he _ hi,mean_pure]
  apply rs_congr
  intro i _
  rw [credit,saved,rs_filter]
  apply rs_congr
  intro q _
  rw [fixed_miss he,wins]
  exact Rat.mul_comm _ _
end Offers
end ConstrainedForest.Law
