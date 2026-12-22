import PrefixColors
/-! Two prefix colors in any clean block, independent of how the tree is oriented. -/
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

variable {Q R : Book I.n}

open Sampled
namespace Lit
variable (w : H.Lit d M L a S A Q) (t : H.Sampled d M L a W S)
    (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T) (ht : I.Tested s.y (H.inkRows d M))
include w t h hi ht

theorem no_three_colors (hc : H.cleanBlock d M L a S A Q=true)
    (hq : q ∈ Q) (hr : r ∈ Q) (hv : v ∈ Q)
    (h1 : ¬H.SamePrefix d M L a S q r) (h2 : ¬H.SamePrefix d M L a S r v)
    (h3 : ¬H.SamePrefix d M L a S q v) : False := by
  obtain ⟨x,hx,z,hz,hp⟩ := (w.line t h).common_path t h hi ⟨_,hq⟩
  let E := fun j => wing A (H.splitLabel d M L a S j) (H.splitLabel d M L a S j x)
  have hm : ∀ i ∈ Q, ∀ j ∈ Q, sub (E i) (E j) ∨ sub (E j) (E i) := by
    intro i hi' j hj
    obtain ⟨ho,hs,_⟩ := w.valid _ hi'
    obtain ⟨hn,hv',_⟩ := w.valid _ hj
    exact t.along_path w.block ho hs hn hv' (mem_verts.mp hx) (mem_verts.mp hz)
      (hp _ hi') (hp _ hj)
  have h1' := different_symm h1
  have h2' := different_symm h2
  have h3' := different_symm h3
  rcases hm q hq r hr with hqr|hrq
  · rcases hm r hr v hv with hrv|hvr
    · exact w.sorted_contra t h hi ht hc hq hr hv hqr hrv h1 h2 h3
    rcases hm q hq v hv with hqv|hvq
    · exact w.sorted_contra t h hi ht hc hq hv hr hqv hvr h3 h2' h1
    · exact w.sorted_contra t h hi ht hc hv hq hr hvq hqr h3' h1 h2'
  · rcases hm q hq v hv with hqv|hvq
    · exact w.sorted_contra t h hi ht hc hr hq hv hrq hqv h1' h3 h2
    rcases hm r hr v hv with hrv|hvr
    · exact w.sorted_contra t h hi ht hc hr hv hq hrv hvq h2 h3' h1'
    · exact w.sorted_contra t h hi ht hc hv hr hq hvr hrq h2' h1' h3'

theorem two_colors (hc : H.cleanBlock d M L a S A Q=true)
    (hr : InSet Q R) (hp : R.Pairwise (fun q r => ¬H.SamePrefix d M L a S q r)) :
    R.length ≤ 2 := by
  cases R with
  | nil => simp
  | cons q R =>
    cases R with
    | nil => simp
    | cons r R =>
      cases R with
      | nil => simp
      | cons v R =>
        have h1 := (List.pairwise_cons.mp hp).1 r List.mem_cons_self
        have h2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 v List.mem_cons_self
        have h3 := (List.pairwise_cons.mp hp).1 v (List.mem_cons_of_mem _ List.mem_cons_self)
        exact False.elim (w.no_three_colors t h hi ht hc (hr q (by simp)) (hr r (by simp))
          (hr v (by simp)) h1 h2 h3)
#print axioms two_colors

end Lit
end ConstrainedForest.Instance.TrailSystem
