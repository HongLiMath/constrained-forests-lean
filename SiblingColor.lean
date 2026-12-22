import SmallNesting
/-! The sibling is entirely on the side of the parent representative. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t

theorem unequal_parent (hr : r ∈ H.sourceBook L a) (ha : A ∈ r.kids)
    (hs : sub q.top A) : r ≠ q := by
  rintro rfl
  have hl := (t.prepared.plan.legal hr).2.1
  exact hl.strict_child ha (BSet.ext fun x => ⟨hl.below _ ha x,hs x⟩)

theorem both_ends (hq : q ∈ H.ordList L a) (hr : r ∈ H.ordList L a)
    (ha : A ∈ r.kids) (hs : sub q.top A) :
    H.splitLabel d M L a S q (repEdge M S r).1=H.splitLabel d M L a S q (repEdge M S r).2 :=
  (t.tree.fundamental (t.rep_mem hq)).others _ (t.rep_mem hr)
    (fun he => t.unequal_parent (ordinary_iff.mp hr).1 ha hs (t.rep_inj hr hq he))

theorem sibling_color (hq : q ∈ H.ordList L a) (hr : r ∈ H.ordList L a)
    (ha : A ∈ r.kids) (hs : sub q.top A) (hx : r.top x=true) (hn : A x=false) :
    H.splitLabel d M L a S q x=H.splitLabel d M L a S q (repEdge M S r).1 := by
  have hl := t.ord_legal hr
  obtain ⟨B,hb,hx'⟩ := hl.covers x hx
  have hd : B≠A := fun he => Bool.noConfusion (hn.symm.trans (he ▸ hx'))
  have hc := t.plain_off_path hq (ordinary_iff.mp hr).1 ha hs hb hd
  have hw : ∀ i, r.top i=true → A i=false → B i=true := by
    intro i hi he
    obtain ⟨C,hC,hz⟩ := hl.covers _ hi
    rcases two_exhaust (Nat.le_of_eq (t.ord_len hr)) hb ha hd hC with rfl|rfl
    · exact hz
    · exact False.elim (Bool.noConfusion (hz.symm.trans he))
  obtain ⟨hu,hv⟩ := t.rep_nodes hr
  have he : A (repEdge M S r).1 ≠ A (repEdge M S r).2 :=
    binary_port hl (t.ord_len hr) ha (t.rep_owner hr)
  cases hy : A (repEdge M S r).1 with
  | false => exact hc _ (mem_verts.mpr hx') _ (mem_verts.mpr (hw _ hu hy))
  | true =>
    have hy' := Bool.eq_false_iff.mpr (fun h' => he (hy.trans h'.symm))
    exact (hc _ (mem_verts.mpr hx') _ (mem_verts.mpr (hw _ hv hy'))).trans
      (t.both_ends hq hr ha hs).symm

end Sampled
end ConstrainedForest.Instance.TrailSystem
