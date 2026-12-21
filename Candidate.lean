import LoadIdentity
/-! Minimizing actual feasible internal costs. Trials can be skipped or
fail validation. The ordinary forest is always included. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet

def blankPrices : Prices where
  W := 0
  W₀ := 0
  D := 0
  B := 0
  Bu := 0
  F := 0
  J := 0
  pre := 0
  H := 0
  Y := 0
  σ := 0
  A := 0
  outside := []
  mean := 0
  binary := 0
  regional := 0
  credit := 0
  exceptions := 0
  served := 0
  other := 0
  rootZero := 0

namespace Instance.Site
variable {I : Instance} (w : I.Site) (xs : List I.Edges)

def valid (F : I.Edges) := w.G.test F && (List.finRange I.m).all (fun e => !F e || w.M e)
def defaultF := w.G.ordinary w.qs
def winner := I.pick I.price w.valid (w.defaultF::xs)
def C := I.cost (w.winner xs)
def premium := (w.baseCost-w.C xs)/2
def fees : I.Point := fun e => w.b₀ e+w.premium xs
def K := I.dropCost w.U w.y (w.fees xs)
def record (p : Prices) : Local where
  K := w.K xs
  C := w.C xs
  K₀ := w.baseCost
  Y := w.Y
  D := w.D
  E := w.excess
  S := w.slack
  r := w.r
  lam := lambdaCF
  prices := p

def Close := (w.record xs blankPrices).Near gain

theorem valid_iff {F : I.Edges} : w.valid F = true ↔ w.G.feasible F ∧ sub F w.M := by
  unfold valid
  rw [Bool.and_eq_true,w.G.test_spec,List.all_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro h e he
    have := h e (mem_all e)
    simp [he] at this
    exact this
  · intro hs e _
    cases he : F e with
    | false => simp
    | true => simp [hs e he]

theorem winner_le {F : I.Edges} (hm : F ∈ w.defaultF::xs) (hf : w.G.feasible F)
    (hs : sub F w.M) : w.C xs ≤ I.cost F := by
  have hw := (I.pick_spec (c:=I.price) hm (w.valid_iff.mpr ⟨hf,hs⟩)).2.2
  rw [I.price_actual,I.price_actual] at hw
  exact hw

theorem premium_eq : 2*w.premium xs = w.baseCost-w.C xs := by
  rw [premium,Rat.mul_comm,Rat.div_mul_cancel (by decide)]

namespace Good
variable {w : I.Site} (h : w.Good)
include h

theorem default_spec : w.G.feasible w.defaultF ∧ sub w.defaultF w.M ∧
    I.cost w.defaultF ≤ 2*w.Y-2*w.totalTime := by
  obtain ⟨hf,hs,hc⟩ := h.growing.ordinary_spec
  exact ⟨hf,sub_trans hs h.growing.terminal_ok.1.restricted,hc⟩

theorem winner_spec :
    w.G.feasible (w.winner xs) ∧ sub (w.winner xs) w.M ∧
    w.C xs ≤ 2*w.Y-2*w.totalTime ∧ w.C xs ≤ w.baseCost := by
  obtain ⟨hf,hs,ht⟩ := h.default_spec
  have hm : w.defaultF ∈ w.defaultF::xs := List.mem_cons_self
  have hv := (I.pick_spec (c:=I.price) hm (w.valid_iff.mpr ⟨hf,hs⟩)).2.1
  obtain ⟨h1,h2⟩ := w.valid_iff.mp hv
  have hc := w.winner_le xs hm hf hs
  exact ⟨h1,h2,Rat.le_trans hc ht,Rat.le_trans hc h.growing.ordinary_cost⟩

theorem fees_nonneg (e : Fin I.m) : 0 ≤ w.fees xs e := by
  have := (h.winner_spec xs).2.2.2
  have := w.premium_eq xs
  have := h.b₀_nonneg e
  unfold fees
  grind

theorem accounting (p : Prices) : (w.record xs p).Accounting gain :=
  ⟨I.cost_nonneg _, (h.winner_spec xs).2.2.2,rfl,h.growing.time_nonneg,
    h.excess_nonneg,h.slack_nonneg,Rat.le_of_lt h.cut_lt,
    lambda_pos,lambda_small,lambda_scale,h.full_identity (w.premium_eq xs)⟩

theorem default_nonneg : 0 ≤ w.totalTime :=
  rs_nonneg (fun v _ => h.growing.last_nonneg v)

end Good

theorem close_iff (p : Prices) : (w.record xs p).Near gain ↔ w.Close xs := by
  constructor
  · intro h; exact ⟨h.positive,h.upper,h.smallD,h.smallSlack,h.smallGap,h.smallCost⟩
  · intro h; exact ⟨h.positive,h.upper,h.smallD,h.smallSlack,h.smallGap,h.smallCost⟩

end Instance.Site
end ConstrainedForest
