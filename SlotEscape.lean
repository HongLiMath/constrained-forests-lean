import SlotGraph
/-! Every member of a matching pair has an edge to a different slot.
This includes the member preserved when just its mate is released. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
def peel (I : Instance) : Position I → Position I
  | [a,b] => release I a b
  | _ => []

variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
theorem local_other (hl : q.Legal) (he : e.localAt q = true)
    (_ha : e.across A = true) : ∃ B ∈ q.kids, A ≠ B ∧ e.across B = true := by
  obtain ⟨B,hb,D,hd,hne,h1,h2⟩ := local_pair hl he
  by_cases h : A = B
  · exact ⟨D,hd,h.symm ▸ hne,h2⟩
  · exact ⟨B,hb,h,h1⟩

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn
include hb
theorem slot_escape (_hp : P ∈ H.positions d M xs q N)
    (hp' : ∀ x ∈ P, x = A ∨ x = C)
    (ha : A ∈ H.unmarked d M xs q) (hc : C ∈ H.unmarked d M xs q) (hd : A ≠ C) :
    ∃ Q ∈ H.positions d M xs q N, P ≠ Q ∧ ∃ b ∈ Q,
      Adj (H.availableGraph d M q) A b := by
  obtain ⟨i,hi,hA,hC⟩ := h.outside_neighbor hm hq ha hc hd
  obtain ⟨B,hB,hne,hitB⟩ := local_other (h.coarse.member _ hq).2.1 (cheap_local hi) hA
  obtain ⟨Q,hQ,he⟩ := (h.position_family hm hq hn xs).cover _ hB
  refine ⟨Q,hQ,?_,B,he,kid_adj.mpr ⟨(unmarked_iff.mp ha).1,hB,hne,i,cheap_allowed hb hi,hA,hitB⟩⟩
  · intro heq
    rcases hp' B (heq.symm ▸ he) with h1|h1
    · exact hne h1.symm
    · rw [h1] at hitB; exact Bool.noConfusion (hC.symm.trans hitB)

theorem has_outlet (hp : [A,C] ∈ H.positions d M xs q N) :
    ∃ Q ∈ H.positions d M xs q N, outlet (H.availableGraph d M q) (peel I) [A,C] Q = true := by
  obtain ⟨hd,ha,hc,_⟩ := h.pair_shape hm hq hn hp
  by_cases hu : C ∈ peel I [A,C]
  · obtain ⟨Q,hq',hne,b,hb',he⟩ := h.slot_escape hm hq hn hb hp (by simp) ha hc hd
    refine ⟨Q,hq',outlet_iff.mpr ⟨hne,?_⟩⟩
    intro v hv hn'
    rcases (show v = A ∨ v = C by simpa using hv) with rfl|rfl
    · exact ⟨b,hb',he⟩
    · contradiction
  · have ht : A ∈ peel I [A,C] := by
      cases h1 : I.f A <;> cases h2 : I.f C <;> simp [peel,release,h1,h2] at hu ⊢
    obtain ⟨Q,hq',hne,b,hb',he⟩ := h.slot_escape hm hq hn hb hp
      (by simp) hc ha (Ne.symm hd)
    refine ⟨Q,hq',outlet_iff.mpr ⟨hne,?_⟩⟩
    intro v hv hn'
    rcases (show v = A ∨ v = C by simpa using hv) with rfl|rfl
    · contradiction
    · exact ⟨b,hb',he⟩
end Placed
end ConstrainedForest.Instance.TrailSystem
