import EmergencyTree
/-! Local minimum auxiliary price, including the case of large
degree excess. The half-excess term pays for a reserve edge at 2p. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n) (e : Link I)

def large := !(H.bufferAt d q.p) && decide (arityLimit ≤ q.kids.length)
def majorPrice := if H.large d q then q.p else 0
def Link.enters := up q.top e.src != up q.top e.dst
def entryFee := rs (H.book d) (fun r => H.majorPrice d r * ind (e.enters r))
def conflictFee := H.majorPrice d q * ind (badEdge I q e.src e.dst)
def auxFee := if e.backup then 2*q.p else e.premiumCost H d + H.entryFee d e + H.conflictFee d q e
def auxTree := (ends M).greedy (H.augLinks d M q) (H.auxFee d q) q.classes
def auxMass := rs (H.localList d M q) (fun i => i.rate H * H.auxFee d q i)
def auxCost := rs (H.auxTree d M q) (H.auxFee d q)

variable {H d M q e} {y : I.Point}
namespace Priced
variable (h : H.Priced d)
include h
theorem major_nn (hq : q ∈ H.book d) : 0 ≤ H.majorPrice d q := by
  rw [majorPrice]
  split
  · exact Rat.le_of_lt (h.coarse.member _ hq).2.2.pos
  · exact Rat.le_refl

theorem entryFee_nn (e : Link I) : 0 ≤ H.entryFee d e :=
  rs_nonneg (fun _ hr => Rat.mul_nonneg (h.major_nn hr) (ind_nonneg _))

theorem conflict_nn (hq : q ∈ H.book d) (e : Link I) : 0 ≤ H.conflictFee d q e :=
  Rat.mul_nonneg (h.major_nn hq) (ind_nonneg _)

theorem aux_nn (hq : q ∈ H.book d) (e : Link I) : 0 ≤ H.auxFee d q e := by
  rw [auxFee]
  split
  · exact Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (h.coarse.member _ hq).2.2.pos)
  · have := e.premium_nn H d
    have := h.entryFee_nn e
    have := h.conflict_nn hq e
    grind

theorem aux_scan (hq : q ∈ H.book d) (M : Engine I) :
    (ends M).Scan (H.augLinks d M q) (H.auxFee d q) q.top q.classes (H.auxTree d M q) :=
  Ends.greedy_spec (h.aug_support hq M) (h.aug_connects hq M) _

theorem aux_tree (hq : q ∈ H.book d) (M : Engine I) :
    (ends M).candidate q.top q.classes (H.augLinks d M q) (H.auxTree d M q) :=
  ⟨(h.aux_scan hq M).unique,fun _ hi => ((h.aux_scan hq M).mem _ hi).1,
    (h.aux_scan hq M).is_tree (h.aug_support hq M) (h.coarse.member _ hq).2.1.nonempty⟩
end Priced

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
include h hm hq
theorem half_cover :
    (ends M).Cover q.top q.classes (H.localList d M q) (Link.rate H)
      (Strata.excess (H.market d M) q.top / 2) := by
  intro D hc hd
  obtain ⟨hs,hl,_⟩ := h.coarse.member q hq
  exact (show ∀ a b c : Rat, 2*a ≤ 2*b+c → a ≤ b+c/2 by
    intro a b c hh; have := twice_half c; grind) _ _ _ (h.partition_bound hm hl hs hc hd)

theorem aux_local :
    H.auxCost d M q ≤ H.auxMass d M q + q.p*Strata.excess (H.market d M) q.top := by
  obtain ⟨hs,hl,hr⟩ := h.coarse.member q hq
  have hn := excess_nn (h.market_ok hm) hs hl.nonempty
  have he := (h.aux_scan hq M).bound (h.aug_support hq M) hl.nonempty
    (fun _ hi => List.mem_append.mpr (.inl hi)) (h.local_rate_nn hm q)
    ((show ∀ x : Rat, 0 ≤ x → 0 ≤ x/2 by intro x hx; have := twice_half x; grind) _ hn)
    (h.half_cover hm hq) (.inr (h.aug_backup hq M (fun i hi => by rw [auxFee,if_pos hi])))
    (fun i _ => h.aux_nn hq i) (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt hr.pos))
  rw [show ∀ a b : Rat, a/2*(2*b)=b*a by
    intro a b; rw [← Rat.mul_assoc,Rat.div_mul_cancel (by decide +kernel),Rat.mul_comm]] at he
  exact he
end Placed
end ConstrainedForest.Instance.TrailSystem
