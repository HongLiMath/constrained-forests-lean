import AlongFrame
/-! Prices for restoring tree edges and a direct road offer. A zero-distance cluster is already connected for free. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

def face (i : Edge I.Vertex) := H.coarseBott d i.1 i.2
def roadFee (i : Edge I.Vertex) := if H.face d i=0 then 0 else d i.1 i.2
def treeFee (i : Edge I.Vertex) :=
  if H.face d i=0 then 0 else if d i.1 i.2 ≤ H.face d i then H.face d i else d i.1 i.2
def directLinks (G : Graph I.Vertex) :=
  (G.filter (fun i => decide (H.face d i ≠ 0))).map fun i => Link.reserve i.1 i.2

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {G : Graph I.Vertex}
theorem bill_edges (H : I.TrailSystem) (d : Table I.n) (G : Graph I.Vertex) :
    rs (H.directLinks d G) (Link.length H d)=rs G (H.roadFee d) := by
  rw [directLinks,rs_map,rs_filter]
  apply rs_congr
  intro i _
  unfold roadFee
  by_cases he : H.face d i=0 <;> simp [he,Link.length]

theorem cheap_road (H : I.TrailSystem) (d : Table I.n) (i : Edge I.Vertex) :
    H.roadFee d i ≤ H.treeFee d i := by
  unfold roadFee treeFee
  split <;> try split
  all_goals grind

theorem nonnegative_tree (H : I.TrailSystem) (d : Table I.n) (i : Edge I.Vertex) (hn : 0 ≤ d i.1 i.2) :
    0 ≤ H.treeFee d i := by
  unfold treeFee
  split <;> try split
  all_goals grind

theorem direct_ok (h : Supported (verts H.P) G) (d : Table I.n) (M : Engine I) :
    H.realizable d M (H.directLinks d G) := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  obtain ⟨h1,h2⟩ := h _ (List.mem_filter.mp hi).1
  exact ⟨rfl,rfl,mem_verts.mp h1,mem_verts.mp h2,Rat.le_refl⟩

theorem direct_stable (h : Supported (verts H.P) G) (hx : Uncut (H.directLinks d G) X)
    (hf : FlatTips (I:=I) (H.coarseBott d) H.P X) : Stable G X := by
  intro i hi
  by_cases he : H.face d i=0
  · exact hf _ _ (mem_verts.mp (h _ hi).1) (mem_verts.mp (h _ hi).2) he
  · exact hx (Link.reserve i.1 i.2) (List.mem_map.mpr ⟨i,List.mem_filter.mpr
      ⟨hi,decide_eq_true he⟩,rfl⟩)
end ConstrainedForest.Instance.TrailSystem
