import Candidate
/-! The expansion function accepts an arbitrary set of future outside
edges. It is evaluated once when the recursive call returns. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)
def uses (U : I.Cut) (F : I.Edges) := cap F (I.cutBit U)
def requests (U : I.Cut) (F : I.Edges) :=
  ((List.finRange I.m).filter (I.uses U F)).map (I.port U)

theorem uses_iff {U : I.Cut} {F : I.Edges} {e : Fin I.m} :
    I.uses U F e = true ↔ I.requested U F e := by simp [uses,requested,cap]
theorem requests_iff {U : I.Cut} {F : I.Edges} {v : I.Vertex} :
    v ∈ I.requests U F ↔ ∃ e, I.requested U F e ∧ I.port U e = v := by
  simp only [requests,List.mem_map,List.mem_filter,mem_all,true_and,I.uses_iff]

def multi (U : I.Cut) (F : I.Edges) : Bool :=
  (List.finRange I.m).any (fun e => I.uses U F e &&
    (List.finRange I.m).any (fun d => I.uses U F d && decide (e ≠ d)))

theorem multi_iff {U : I.Cut} {F : I.Edges} :
    I.multi U F = true ↔ ∃ e d, I.requested U F e ∧ I.requested U F d ∧ e ≠ d := by
  simp only [multi,List.any_eq_true,mem_all,true_and,Bool.and_eq_true,I.uses_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨e,he,d,hd,hne⟩
    exact ⟨e,d,he,hd,hne⟩
  · rintro ⟨e,d,he,hd,hne⟩
    exact ⟨e,he,d,hd,hne⟩

theorem request_bill (U : I.Cut) (F : I.Edges) (g : I.Coord) :
    rs (I.requests U F) g = I.outsideSum U (I.integral F) g := by
  unfold requests outsideSum boundary
  rw [rs_map,rs_filter]
  apply rs_congr
  intro e _
  unfold uses cap chargeOn integral
  cases F e <;> cases I.cutBit U e <;> simp

namespace Site
variable {I : Instance} (w : I.Site) (xs : List I.Edges)

def joined (F : I.Edges) := w.G.accommodate w.M w.qs w.finish w.ref (I.requests w.U F)
def recover (F : I.Edges) := if I.multi w.U F then w.joined F else w.winner xs
def safe : I.Point := fun e => if 0 ≤ w.fees xs e then w.fees xs e else 0
def plan : I.Plan where
  region := w.U
  hub := w.a
  extra := w.safe xs
  nonnegative := by intro e _; unfold safe; split <;> grind
  recover := w.recover xs

namespace Good
variable {w : I.Site} (h : w.Good)
include h

theorem safe_eq : w.safe xs = w.fees xs := by
  funext e
  rw [safe,if_pos (h.fees_nonneg xs e)]

theorem joined_spec (F : I.Edges) :
    w.G.feasible (w.joined F) ∧ I.connects w.U F (w.joined F) ∧ sub (w.joined F) w.M ∧
      I.cost (w.joined F) ≤ w.baseCost + I.boundary w.U (I.integral F) w.b₀ := by
  have hr : ∀ u ∈ I.requests w.U F, w.G.Links w.M w.ref u := by
    intro u hu
    obtain ⟨e,he,rfl⟩ := I.requests_iff.mp hu
    exact h.connected h.ref_mem (I.port_mem he)
  obtain ⟨hf,hc,hs,hcost⟩ := w.G.accommodate_spec h.growing hr
  refine ⟨hf,?_,hs,?_⟩
  · intro e d he hd
    have hl := hc _ (I.requests_iff.mpr ⟨e,he,rfl⟩) _ (I.requests_iff.mpr ⟨d,hd,rfl⟩)
    unfold Links at hl
    rw [I.restrict_components] at hl
    exact hl
  · let g := fun u => w.res w.ref u + w.G.idle w.qs u
    change I.cost (w.joined F) ≤ w.baseCost + rs (I.requests w.U F) g at hcost
    rw [I.request_bill] at hcost
    exact hcost

theorem recover_spec (p : Prices) (F : I.Edges) :
    w.G.feasible (w.recover xs F) ∧ I.connects w.U F (w.recover xs F) ∧
    sub (w.recover xs F) w.M ∧
    Purchase (w.record xs p) (I.cost (w.recover xs F)) (I.boundary w.U (I.integral F) (w.fees xs)) := by
  unfold recover
  split
  next hm =>
    obtain ⟨e,d,he,hd,hne⟩ := I.multi_iff.mp hm
    obtain ⟨hf,hc,hs,hw⟩ := h.joined_spec F
    exact ⟨hf,hc,hs,I.purchase_many w.b₀ (w.record xs p) he hd hne (w.premium_eq xs) hw⟩
  next hm =>
    have hfew : ∀ e d, I.requested w.U F e → I.requested w.U F d → e = d := by
      intro e d he hd
      apply Classical.byContradiction
      intro hne
      exact hm (I.multi_iff.mpr ⟨e,d,he,hd,hne⟩)
    have hw := h.winner_spec xs
    exact ⟨hw.1,I.few_ports hfew _,hw.2.1,
      I.purchase_few F _ _ (fun e _ => h.fees_nonneg xs e) Rat.le_refl⟩

theorem plan_sound (p : Prices) (hc : (w.record xs p).Construction gain) :
    (w.plan xs).Sound gain w.y := by
  obtain ⟨ha,ht⟩ := (I.trace_in _ _).mp h.chosen.hub
  obtain ⟨b,hne,hb⟩ := h.chosen.second
  refine ⟨ha,ht,⟨b,hne,(I.trace_in _ _).mp hb⟩,w.zero,fun F => (h.recover_spec xs p F).1,
    fun F => (h.recover_spec xs p F).2.1,?_⟩
  dsimp only [plan]
  rw [h.safe_eq xs]
  exact ⟨w.record xs p,rfl,hc,fun F => (h.recover_spec xs p F).2.2.2⟩

end Good
end Site
end ConstrainedForest.Instance
