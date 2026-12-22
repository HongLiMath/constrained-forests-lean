import KnownStops
/-! A crossing of a block can only come from a strict ancestor. At a child these ancestors are its parent and the ancestors of the parent. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def srcRank {n : Nat} (r : Branch n) := card r.top
def superior (A : I.Cut) (r : Branch I.n) := coveredBy A r.top && !coveredBy r.top A
variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M)) (hn : ConvexRecovery N)
include t

omit t in
theorem superior_iff : superior A r=true ↔ sub A r.top ∧ ¬sub r.top A := by
  simp [superior,←Bool.not_eq_true,covered_iff]

theorem superior_above (hr : r ∈ H.sourceBook L a)
    (hq : q ∈ H.sourceBook L a) (ha : A ∈ q.kids) (hu : superior A r=true) :
    sub q.top r.top := by
  obtain ⟨hs,hn⟩ := superior_iff.mp hu
  have hl := (t.joined.member _ hq).2.1
  obtain ⟨x,hx⟩ := hl.live _ ha
  by_cases he : r=q
  · rw [he];exact sub_refl _
  rcases t.joined.block_order (t.joined.is_block hq) (t.joined.is_block hr) with hh|hh|hh
  · exact hh
  · obtain ⟨B,hb,hb'⟩ := t.joined.descendant hr hq he hh
    have ht := hl.separate _ hb _ ha x (hb' x (hs x hx)) hx
    exact False.elim (hn (ht ▸ hb'))
  exact False.elim (Bool.noConfusion ((hh x (hl.below _ ha x hx)).symm.trans (hs x hx)))

theorem late_child (hq : q ∈ H.sourceBook L a) (ha : A ∈ q.kids)
    (hr : r ∈ H.sourceBook L a) (hu : superior A r=true) :
    srcRank q < srcRank r ∨ r=q := by
  by_cases he : r=q
  · exact .inr he
  exact .inl (t.joined.desc_card hq hr (Ne.symm he) (t.superior_above hr hq ha hu))

theorem late_top (hq : q ∈ H.sourceBook L a)
    (hr : r ∈ H.sourceBook L a) (hu : superior q.top r=true) : srcRank q < srcRank r := by
  obtain ⟨hs,hn⟩ := superior_iff.mp hu
  exact t.joined.desc_card hq hr (by rintro rfl;exact hn (sub_refl _)) hs

theorem superior_cross (ha : IsBlock H.P (H.sourceBook L a) A)
    (hr : r ∈ H.sourceBook L a) (he : e ∈ S r) (hc : e.across A=true) :
    superior A r=true := by
  obtain ⟨hx,hy,hu,hv,_⟩ := end_info M (t.joined.member _ hr).2.1
    (List.mem_filter.mp (t.on_source hr he)).2
  rw [Link.across,hx,hy] at hc
  change (A ((ends M).left e) != A ((ends M).right e))=true at hc
  have hn : ¬sub r.top A := by
    intro hs
    rw [hs _ hu,hs _ hv] at hc
    contradiction
  refine superior_iff.mpr ⟨?_,hn⟩
  rcases t.joined.block_order (t.joined.is_block hr) ha with h1|h1|h1
  · contradiction
  · exact h1
  rw [h1 _ hu,h1 _ hv] at hc
  contradiction

end Sampled
end ConstrainedForest.Instance.TrailSystem
