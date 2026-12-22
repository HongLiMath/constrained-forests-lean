import BinaryConnector
/-! Every edge of the reassembled tree is new, or an old edge outside the replacements. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open BSet Planar Strata Kruskal Off FG Law
variable {I : Instance} {α : Type}

namespace Trades
variable {H : I.TrailSystem} {d : Table I.n} {M : Engine I} {L : Book I.n} {a : I.Cut → Bool}
    {j : Nat} {q r v w : Branch I.n} {S : Choice I} {s : I.Site} {W C F T : Rat}
    {A : Trades I α} {i k l : α} {m : Move I} {g : α → Option (Move I)}
    {e f : Edge I.Vertex} {X U V Y Z : I.Cut} {ρ : Rat}

open Sampled
variable {Q : Book I.n} {z : Branch I.n → Edge I.Vertex}
    (t : H.Sampled d M L a W S) (hs : Subfamily (H.ordList L a) Q)
include t
theorem preserved (hq : q ∈ H.ordList L a) (hn : q ∉ Q) :
    repEdge M S q ∈ frame (H.coarseBott d) H.P (H.sourceBook L a) (repair M S Q z) := by
  apply frame_has (ordinary_iff.mp hq).1
  simp [repair,hn,t.sole hq]

include hs
theorem free_old (he : H.face d e=0) : e ∉ Q.map (repEdge M S) := by
  intro hh
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hh
  rw [t.rep_price (hs.incl _ hr)] at he
  exact Rat.ne_of_gt (t.ord_pos (hs.incl _ hr)) he

theorem old_or_new (he : e ∈ frame (H.coarseBott d) H.P (H.sourceBook L a) (repair M S Q z)) :
    (e ∈ H.sampleTree d M L a S ∧ e ∉ Q.map (repEdge M S)) ∨ ∃ r ∈ Q, e=z r := by
  rcases List.mem_append.mp he with he|he
  · exact .inl ⟨List.mem_append.mpr (.inl he),free_old t hs (on_tip he).2.2⟩
  obtain ⟨r,hr,hh⟩ := List.mem_flatMap.mp he
  rcases List.mem_append.mp hh with hx|hx
  · rw [repair] at hx
    by_cases hn : r ∈ Q
    · rw [if_pos hn,List.mem_singleton] at hx
      exact .inr ⟨_,hn,hx⟩
    rw [if_neg hn] at hx
    refine .inl ⟨frame_has hr hx _ _,?_⟩
    intro hu
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
    have ho := hs.incl _ hq
    have ht := t.joined.unique_owner hr (ordinary_iff.mp ho).1
      ((t.connector hr).own _ hx) (t.rep_owner ho)
    exact hn (ht.symm ▸ hq)
  · obtain ⟨B,_,hb⟩ := List.mem_flatMap.mp hx
    exact .inl ⟨List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨r,hr,
      List.mem_append.mpr (.inr hx)⟩)),free_old t hs (on_tip hb).2.2⟩

end Trades
end ConstrainedForest.Instance.TrailSystem
