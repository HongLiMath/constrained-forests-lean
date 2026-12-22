import GreenSource
/-! Compute the unique source containing every path in each green group. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {k : Key I} {x z y' : I.Vertex} {b : Bool} {p : Trail I}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Priced d) (hk : k ∈ H.groups d)
include g h hk

omit g in
theorem own_local (hs : H.SplitAt d k q) (hp : p ∈ H.G) (ho : H.own d k p=true) :
    (Link.path p).localAt q=true := by
  obtain ⟨u,hu,he⟩ := Placed.own_key hp ho
  obtain ⟨hx,hy⟩ := label_iff.mp he
  obtain ⟨hv,ht⟩ := mem_cluster.mp hu
  change q.owns p.src p.dst=true
  rw [hx,hy]
  rcases h.key_sides hk hv ht false with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact hs false _ _ h1 h2
  · exact hs true _ _ h2 h1

theorem green_source (hp : p ∈ H.G) (hg : H.green d k p=true) :
    Link.path p ∈ H.localList d M q ∧ q ∈ H.sourceBook L a ↔
      locate (H.sourceBook L a) k=some q := by
  obtain ⟨r,hr,he,hs⟩ := g.group_source h hk
  have hl := own_local h hk hs hp (green_iff.mp hg).2.1
  rw [he,Option.some.injEq]
  constructor
  · rintro ⟨ht,hq⟩
    exact g.plan.regional_layout.unique_owner hr hq hl (List.mem_filter.mp ht).2
  · rintro rfl
    exact ⟨List.mem_filter.mpr ⟨List.mem_cons_of_mem _
      (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p,hp,rfl⟩))),hl⟩,hr⟩

theorem separate_children (he : locate (H.sourceBook L a) k=some q) (ha : A ∈ q.kids)
    (b : Bool) : disj A (H.fineSide d k b) ∨ disj A (H.fineSide d k (!b)) := by
  obtain ⟨r,_,hr,hs⟩ := g.group_source h hk
  have hh := Option.some.inj (hr.symm.trans he)
  subst r
  by_cases ht : ∃ x, A x=true ∧ H.fineSide d k b x=true
  · obtain ⟨x,hx,hx'⟩ := ht
    exact Or.inr fun z hz => Bool.eq_false_iff.mpr fun hz' =>
      Branch.separated (hs b x z hx' hz') ha hx hz
  · exact Or.inl fun x hx => Bool.eq_false_iff.mpr fun hy => ht ⟨x,hx,hy⟩

#print axioms green_source
#print axioms separate_children

end Prepared
end ConstrainedForest.Instance.TrailSystem
