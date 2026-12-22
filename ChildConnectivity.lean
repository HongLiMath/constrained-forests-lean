import ChildLabels
/-! Connectivity also descends from the induced child graph to the
terminal partition. All edges used are local to the indicated group. -/
set_option autoImplicit false
namespace ConstrainedForest
open Off Strata Planar BSet Kruskal
variable {n : Nat} {V : List (Mask n)} {P A : Mask n} {x : Fin n} {D : Group n}
def childBit (Y : Mask n) (A : Mask n) :=
  (List.finRange n).any fun i => A i && Y i

theorem Strata.Division.read_child (h : Division P V) (ha : A ∈ V) (hx : A x = true)
    (hr : (atoms V).refines D) (z : Fin n) : childBit (D.cell z) A = D.cell z x := by
  apply Bool.eq_iff_iff.mpr
  simp only [childBit,List.any_eq_true,Bool.and_eq_true]
  exact ⟨fun ⟨i,_,hi,hz⟩ => D.trans hz (hr _ _ (h.together ha hi hx)),
    fun hz => ⟨x,mem_all _,hx,hz⟩⟩

namespace Instance.TrailSystem
variable {I : Instance} {M : Engine I} {q : Branch I.n} {es : List (Link I)}
    {e : Link I} {A C : I.Cut} {D : Group I.n}
theorem label_ends (hl : q.Legal) (ha : A ∈ q.kids) (hc : C ∈ q.kids)
    (hx : up A e.src = true) (hy : up C e.dst = true)
    (hr : (atoms q.kids).refines D) (z : I.Vertex)
    (he : (ends M).openEdge D e = false) : childBit (D.cell z) A = childBit (D.cell z) C := by
  cases ex : e.src with
  | none => rw [ex] at hx; contradiction
  | some x =>
    cases ey : e.dst with
    | none => rw [ey] at hy; contradiction
    | some y =>
      rw [ex] at hx
      rw [ey] at hy
      have hh : D.cell x y = true := by simpa [Ends.openEdge,ends,ex,ey] using he
      rw [hl.read_child ha (x:=x) hx hr,hl.read_child hc (x:=y) hy hr]
      exact D.stable_cell z x y hh

theorem graph_connects (M : Engine I) (hl : q.Legal)
    (hj : FG.Joins q.kids (kidGraph q.kids es)) :
    (ends M).connects q.top q.classes (es.filter fun i => i.localAt q) := by
  intro D hr hn
  rw [q.classes_eq] at hr
  apply Classical.byContradiction
  intro h0
  apply hn
  intro x y hx hy
  have hh : FG.Coherent q.kids (kidGraph q.kids es) (childBit (D.cell x)) := by
    intro A ha C hc he
    obtain ⟨_,_,hd,e,hem,hea,hec⟩ := kid_adj.mp he
    have hs : (ends M).openEdge D e = false := Bool.eq_false_iff.mpr (fun hw => h0
      ⟨e,List.mem_filter.mpr ⟨hem,across_local hl ha hc hd hea hec⟩,hw⟩)
    rcases oriented_hits hl ha hc hd hea hec with ⟨hu,hv⟩|⟨hu,hv⟩
    · exact label_ends hl ha hc hu hv hr _ hs
    · exact (label_ends hl hc ha hu hv hr _ hs).symm
  obtain ⟨A,ha,hx'⟩ := hl.covers _ hx
  obtain ⟨C,hc,hy'⟩ := hl.covers _ hy
  have he := hj _ hh _ ha _ hc
  rw [hl.read_child ha hx' hr,hl.read_child hc hy' hr,D.refl] at he
  exact he.symm

theorem connects_part (M : Engine I) (hd : Division q.top q.kids)
    (hj : FG.Joins q.kids (kidGraph q.kids es)) :
    (ends M).connects q.top q.classes (es.filter fun i => i.localAt q) := by
  intro D hr hn
  have he : 2 ≤ q.kids.length := by
    apply Classical.byContradiction
    intro h0
    apply hn
    intro x y hx hy
    rw [q.classes_eq] at hr
    by_cases hs : ∃ A ∈ q.kids, A x = true ∧ A y = true
    · obtain ⟨A,ha,hu,hv⟩ := hs
      exact hr _ _ (hd.together ha hu hv)
    exact False.elim (h0 (hd.arity hx hy (fun A ha hu hv => hs ⟨A,ha,hu,hv⟩)))
  exact graph_connects M ⟨hd,he⟩ hj _ hr hn
end Instance.TrailSystem
end ConstrainedForest
