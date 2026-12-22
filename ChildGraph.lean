import LeafRemainder
/-! The simple adjacency graph on child masks. Equality of the finite
Boolean masks is tested on the terminal index list. -/
set_option autoImplicit false
namespace ConstrainedForest
open Off Kruskal Planar Strata BSet
instance maskDecidableEq (n : Nat) : DecidableEq (Fin n → Bool) :=
  fun x y => decidable_of_iff (Near.same x y) Near.same_eq

namespace Instance.TrailSystem
variable {I : Instance} (V : List I.Cut) (es : List (Link I))
def kidGraph := FG.generate V (fun A C => decide (A ≠ C) &&
  es.any (fun e => e.across A && e.across C))

variable {V es} {q : Branch I.n} {A C : I.Cut} {e : Link I}
theorem kid_adj : FG.Adj (kidGraph V es) A C ↔
    A ∈ V ∧ C ∈ V ∧ A ≠ C ∧ ∃ e ∈ es, e.across A = true ∧ e.across C = true := by
  simp only [kidGraph,FG.adjacent_generated,Bool.and_eq_true,List.any_eq_true,decide_eq_true_iff]
  constructor
  · rintro ⟨ha,hc,⟨hd,h⟩|⟨hd,eh⟩⟩
    · exact ⟨ha,hc,hd,h⟩
    · obtain ⟨e,he,hec,hea⟩ := eh
      exact ⟨ha,hc,Ne.symm hd,e,he,hea,hec⟩
  · exact fun ⟨ha,hc,h⟩ => ⟨ha,hc,.inl h⟩

theorem across_of_ends (hl : q.Legal) (ha : A ∈ q.kids) (hc : C ∈ q.kids) (hd : A ≠ C)
    (hx : up A e.src = true) (hy : up C e.dst = true) :
    e.across A = true ∧ e.across C = true := by
  have he : up C e.src = false := Bool.eq_false_iff.mpr (fun hi => hd (hl.one ha hc hx hi))
  have hf : up A e.dst = false := Bool.eq_false_iff.mpr (fun hi => hd (hl.one ha hc hi hy))
  simp [Link.across,hx,hy,he,hf]

theorem local_of_ends (hl : q.Legal) (ha : A ∈ q.kids) (hc : C ∈ q.kids) (hd : A ≠ C)
    (hx : up A e.src = true) (hy : up C e.dst = true) : e.localAt q = true := by
  unfold Link.localAt
  cases ex : e.src with
  | none => rw [ex] at hx; contradiction
  | some x =>
    cases ey : e.dst with
    | none => rw [ey] at hy; contradiction
    | some y =>
      rw [ex] at hx
      rw [ey] at hy
      exact hl.owns_of ha hc hd (a:=x) (b:=y) hx hy

theorem across_local (hl : q.Legal) (ha : A ∈ q.kids) (hc : C ∈ q.kids) (hd : A ≠ C)
    (hea : e.across A = true) (hec : e.across C = true) : e.localAt q = true := by
  rcases oriented_hits hl ha hc hd hea hec with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact local_of_ends hl ha hc hd hx hy
  · exact local_of_ends hl hc ha (Ne.symm hd) hx hy

theorem local_pair (hl : q.Legal) (he : e.localAt q = true) :
    ∃ A ∈ q.kids, ∃ C ∈ q.kids, A ≠ C ∧ e.across A = true ∧ e.across C = true := by
  obtain ⟨x,y,A,C,hx,hy,ha,hc,hd,hu,hv⟩ := hl.endpoints he
  refine ⟨A,ha,C,hc,hd,across_of_ends hl ha hc hd ?_ ?_⟩
  · rw [hx]; exact hu
  · rw [hy]; exact hv
end Instance.TrailSystem
end ConstrainedForest
