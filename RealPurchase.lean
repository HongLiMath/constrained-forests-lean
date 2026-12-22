import CleanWitness
/-! Local purchases give genuine terminal edges at cost bounded by their tickets. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t

variable {G : Graph I.Vertex} {label : List Bool} {k₀ : Nat}

omit t in
theorem link_test (hl : r.Legal) (he : e.localAt r=true) (X : I.Cut) :
    straddles X (graphEnd (ends M) e)=e.across X := by
  obtain ⟨h1,h2,_⟩ := end_info M hl he
  rw [Link.across,h1,h2]
  rfl

theorem link_support (hr : r ∈ H.sourceBook L a) (he : e ∈ H.localList d M r) :
    H.P (graphEnd (ends M) e).1=true ∧ H.P (graphEnd (ends M) e).2=true := by
  obtain ⟨hs,hl,_⟩ := t.joined.member _ hr
  obtain ⟨_,_,hx,hy,_⟩ := end_info M hl (e:=e) (List.mem_filter.mp he).2
  exact ⟨hs _ hx,hs _ hy⟩

theorem link_road (hf : H.TrailBound d) (hr : r ∈ H.sourceBook L a)
    (he : e ∈ H.localList d M r) : H.roadFee d (graphEnd (ends M) e) ≤ e.ticket H d := by
  obtain ⟨hs,hl,_⟩ := t.joined.member _ hr
  have ha := from_inventory hf hs hl he
  have hx := (t.prepared.plan.regional_fee hr (e:=e) (List.mem_filter.mp he).2).1
  have hy : H.face d (graphEnd (ends M) e)=e.price H d := by
    rw [Link.price,ha.source,ha.target];rfl
  rw [roadFee,hy,if_neg (Rat.ne_of_gt hx)]
  exact Rat.le_trans ha.price (e.length_bound H d)

include h
theorem purchase_ok (he : e ∈ H.binaryLinks d M L a S) :
    ∃ r ∈ H.sourceBook L a, e ∈ H.localList d M r := by
  obtain ⟨o,ho,he⟩ := List.mem_flatMap.mp he
  exact ⟨_,(rises_iff.mp ho).1,t.selected_local h ho he⟩

theorem purchase_graph : Supported (verts H.P) (H.binaryGraph d M L a S) := by
  intro i hi
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
  obtain ⟨_,hr,hx⟩ := t.purchase_ok h he
  obtain ⟨h1,h2⟩ := t.link_support hr hx
  exact ⟨mem_verts.mpr h1,mem_verts.mpr h2⟩

theorem purchase_price (hf : H.TrailBound d) :
    rs (H.binaryGraph d M L a S) (H.roadFee d) ≤ rs (H.binaryLinks d M L a S) (Link.ticket H d) := by
  rw [binaryGraph,rs_map]
  apply rs_mono
  intro e he
  obtain ⟨_,hr,hx⟩ := t.purchase_ok h he
  exact t.link_road hf hr hx

end Sampled
end ConstrainedForest.Instance.TrailSystem
