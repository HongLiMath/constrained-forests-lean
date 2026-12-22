import SourceOwner
/-! A single source in the contracted book separates every pair of opposite fine sides. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

def locate (k : Key I) := L.find? (fun q => q.owns (some k.1) (some k.2))
def SplitAt (k : Key I) (q : Branch I.n) := ∀ (b : Bool) (x z : I.Vertex),
  H.fineSide d k b x=true → H.fineSide d k (!b) z=true → q.owns (some x) (some z)=true

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {k : Key I} {x z y' : I.Vertex} {b : Bool} {p : Trail I}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Priced d) (hk : k ∈ H.groups d)
include g h hk

theorem group_source :
    ∃ q ∈ H.sourceBook L a, locate (H.sourceBook L a) k=some q ∧ H.SplitAt d k q := by
  have hx := h.anchor_mem hk false
  have hy := h.anchor_mem hk true
  have hh := g.plan.regional_layout
  obtain ⟨r,hr,he⟩ := hh.owned (H.side_sub d k false _ hx) (H.side_sub d k true _ hy)
    (h.side_separated hk hx hy)
  unfold locate
  cases hf : (H.sourceBook L a).find? (fun q => q.owns (some k.1) (some k.2)) with
  | none => exact False.elim (List.find?_eq_none.mp hf _ hr he)
  | some q =>
    have hq := List.mem_of_find?_eq_some hf
    have ht := List.find?_some hf
    change q.owns (some k.1) (some k.2)=true at ht
    have hu := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ht).1
    have hp : ∀ b, sub (H.fineSide d k b) q.top := by
      intro b
      cases b
      · exact g.source_sides h hk hq false _ _ hx hy hu.1 hu.2
      · exact g.source_sides h hk hq true _ _ hy hx hu.2 hu.1
    refine ⟨q,hq,rfl,?_⟩
    intro b x z hx' hz'
    have hl := (g.plan.legal hq).2.1
    obtain ⟨A,ha,hA⟩ := hl.covers x (hp b _ hx')
    obtain ⟨B,hb,hB⟩ := hl.covers z (hp (!b) _ hz')
    refine hl.owns_of ha hb ?_ hA hB
    intro hab
    subst B
    have h1 := g.child_sides h hk hq ha b x z hx' hz' hA hB
    have h2 := g.child_sides h hk hq ha (!b) z x hz' (by simpa using hx') hB hA
    cases b
    · exact Branch.separated ht ha (h1 _ hx) (h2 _ hy)
    · exact Branch.separated ht ha (h2 _ hx) (h1 _ hy)

end Prepared
end ConstrainedForest.Instance.TrailSystem
