import SingleShort
/-! Each table site has a short partner across the source partition at exactly the group bottleneck. -/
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
include t h

open Prepared
variable {G : Graph I.Vertex}
variable {w : Hop I.n} {y' x' z' : I.Vertex} {l' j' : Key I}

omit t in
theorem start_quote (hj : j' ∈ H.groups d) (hl : l' ∈ H.starts d)
    (he : H.identified d l' j') :
    H.coarseBott d l'.1 l'.2=H.ownerPrice d j' := by
  exact (H.fine_agree d (key_pos (start_key hl)) (h.placed.price_pos hj)
    (h.placed.cluster_scale hj (mem_cluster.mpr ⟨start_key hl,he⟩)).1).2.2.2.1

theorem short_exit (hj : j' ∈ H.atSource d L a v) (hx : H.sites d j' x=true) :
    ∃ z, v.owns (some x) (some z)=true ∧
      H.coarseBott d x z=H.ownerPrice d j' ∧ d x z ≤ 10*H.ownerPrice d j' := by
  have hg := (atSource_iff.mp hj).1
  obtain ⟨l,hl,he,hx',hd⟩ := h.placed.site_partner hg hx
  have hp := start_quote h hg hl he
  have ho := t.prepared.start_at h hj hl he
  have ht := (show ∀ x p : Rat, 0 < p → x ≤ 2*p → x ≤ 10*p by intros;grind)
    _ _ (h.placed.owner_bound hg).1 hd
  rcases hx' with rfl|rfl
  · exact ⟨l.2,ho,hp,ht⟩
  obtain ⟨ha,hb⟩ := h.placed.key_terms (start_key hl)
  rw [(H.coarse_ultra d h.placed.nonneg).symm ha hb] at hp
  rw [h.placed.terminal_metric.symm ha hb] at ht
  refine ⟨l.1,?_,hp,ht⟩
  simp only [Branch.owns,Strata.both] at ho ⊢
  simpa only [Bool.and_comm] using ho
#print axioms short_exit

end Sampled
end ConstrainedForest.Instance.TrailSystem
