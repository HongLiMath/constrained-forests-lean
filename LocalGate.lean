import ReorderedGap
/-! Locate a low-capacity cut immediately before, through, or
immediately after a non-bilateral slot. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)

def NarrowAt (W L : Strand I) (P : Position I) :=
  H.lowGap d M q W L.flatten = true ∨
    (∃ a ∈ P, H.lowGap d M q W (L.flatten++[a]) = true) ∨
    H.lowGap d M q W (L.flatten++P) = true
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {W L R : Strand I} {U V : Position I} {B : I.Cut}

theorem flat_parts (hw : W=L++P::R) :
    W.flatten = L.flatten++P++R.flatten := by simp [hw]

theorem parts_slot (hw : W=L++P::R) : P ∈ W := by simp [hw]
namespace Line
variable (w : H.Line d M xs q N W)
include w

theorem miss_left (h : H.Placed d y) (hm : H.Ready M) (hl : q.Legal)
    (hw : W=L++P::R) (hq' : Q ∈ L) (he : Adj (H.slotTree d M xs q N) Q P)
    (hn : reaches (H.cheapGraph d M q) P Q = false) : H.NarrowAt d M q W L P := by
  have hp := parts_slot hw
  obtain ⟨a,b,ho,hd⟩ := only_carrier (w.pair hp) hn
  have ha := w.unmarked a (List.mem_flatten.mpr ⟨P,hp,ho.left⟩)
  have hx : W.flatten = L.flatten ++ (P::R).flatten := by rw [hw,List.flatten_append]
  have hz := w.split_side hl hx (List.mem_flatten.mpr ⟨P,List.mem_cons_self,ho.left⟩)
  have ht : ∀ e ∈ H.track d M q W, e.across (unite L.flatten) = true → e.across a = true := by
    intro e hi hc
    obtain ⟨u,hu,v,hv,_,hv',hg⟩ := w.boundary_edge hl hw hq' List.mem_cons_self he hi hc
    rwa [hd _ hv _ hu hg.symm] at hv'
  exact (h.pick_side hm ha hz ht).imp_right (fun hh => .inl ⟨a,ho.left,hh⟩)

theorem miss_right (h : H.Placed d y) (hm : H.Ready M) (hl : q.Legal)
    (hw : W=L++P::R) (hq' : Q ∈ R) (he : Adj (H.slotTree d M xs q N) P Q)
    (hn : reaches (H.cheapGraph d M q) P Q = false) : H.NarrowAt d M q W L P := by
  have hp := parts_slot hw
  obtain ⟨a,b,ho,hd⟩ := only_carrier (w.pair hp) hn
  have ha := w.unmarked a (List.mem_flatten.mpr ⟨P,hp,ho.left⟩)
  have hx := flat_parts hw
  have hz : disj (unite R.flatten) a := by
    have hu := disj_symm (w.split_kids hl hx).2.2
    intro i hi
    exact Bool.eq_false_iff.mpr fun hh =>
      Bool.noConfusion ((hu i hi).symm.trans (sub_unite (List.mem_append.mpr (.inr ho.left)) i hh))
  have hlr : W=(L++[P])++R := by simp [hw]
  have hk : W.flatten = (L++[P]).flatten++R.flatten := by rw [hlr,List.flatten_append]
  have ht : ∀ e ∈ H.track d M q W, e.across (unite R.flatten) = true → e.across a = true := by
    intro e hi hc
    have hb := (on_track.mp hi).2
    rw [hk] at hb
    have hc' := (Link.both_sides hb (w.split_kids hl hk).2.2).trans hc
    obtain ⟨u,hu,v,hv,hu',_,hg⟩ := w.boundary_edge hl hlr (by simp) hq' he hi hc'
    rwa [hd _ hu _ hv hg] at hu'
  rcases h.pick_side hm ha hz ht with hh|hh
  · right; right
    rwa [lowGap,w.widths_eq hl hx]
  · right; left
    have hh' := (List.Perm.of_eq hx).trans (pair_perm ho L.flatten R.flatten)
    refine ⟨b,ho.right,?_⟩
    rwa [lowGap,w.perm_fees hl hh']
end Line
end ConstrainedForest.Instance.TrailSystem
