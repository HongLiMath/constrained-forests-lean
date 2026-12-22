import InterfaceBill
/-! Every charged edge at a whole-position cut uses the two
positions at the cut. No chord or extra edge can skip a position. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)

variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {W L R : Strand I} {U V : Position I} {B : I.Cut}

theorem split_sub {α : Type} {Z U V : List α} (hz : Subfamily Z (U++V)) :
    Subfamily Z U ∧ Subfamily Z V ∧ ∀ a ∈ U, a ∉ V := by
  obtain ⟨hu,hv,hh⟩ := List.nodup_append.mp hz.unique
  exact ⟨⟨hu,fun _ ha => hz.incl _ (List.mem_append.mpr (.inl ha))⟩,
    ⟨hv,fun _ hb => hz.incl _ (List.mem_append.mpr (.inr hb))⟩,
    fun _ ha hb => hh _ ha _ hb rfl⟩
namespace Line
variable (w : H.Line d M xs q N W)
include w

theorem split_kids (hl : q.Legal) (hw : W.flatten = U++V) :
    Subfamily q.kids U ∧ Subfamily q.kids V ∧ disj (unite U) (unite V) := by
  have hh := w.flat
  rw [hw] at hh
  obtain ⟨hu,hv,hd⟩ := split_sub hh
  exact ⟨hu,hv,Disjoint_unions hl.toDivision hu.incl hv.incl hd⟩

theorem widths_eq (hl : q.Legal) (hw : W.flatten = U++V) :
    H.gapFee d M q W U = H.gapFee d M q W V :=
  sides_equal H d M q hw (w.split_kids hl hw).2.2

theorem boundary_edge (hl : q.Legal) (hw : W=L++R)
    (hp : P ∈ L) (hq' : Q ∈ R) (ha : Adj (H.slotTree d M xs q N) P Q)
    (he : e ∈ H.track d M q W) (hx : e.across (unite L.flatten) = true) :
    ∃ a ∈ P, ∃ b ∈ Q, e.across a = true ∧ e.across b = true ∧
      Adj (H.cheapGraph d M q) a b := by
  have hf : W.flatten = L.flatten++R.flatten := by rw [hw,List.flatten_append]
  have hk := w.follows
  have hd := w.within
  rw [hw] at hk hd
  obtain ⟨h1,h2,h3⟩ := w.split_kids hl hf
  obtain ⟨hc,ht⟩ := on_track.mp he
  rw [hf] at ht
  obtain ⟨a,hm,hu⟩ := Link.union_child hx
  obtain ⟨b,hn,hv⟩ := Link.union_child ((Link.both_sides ht h3).symm.trans hx)
  obtain ⟨U,hU,ha'⟩ := List.mem_flatten.mp hm
  obtain ⟨V,hV,hb'⟩ := List.mem_flatten.mp hn
  have hh : a ≠ b := by
    intro h
    have h0 := w.flat
    rw [hf] at h0
    exact (split_sub h0).2.2 _ hm (h.symm ▸ hn)
  have hg : Adj (H.cheapGraph d M q) a b :=
    kid_adj.mpr ⟨h1.incl _ hm,h2.incl _ hn,hh,e,hc,hu,hv⟩
  have hs : U ∈ W := by rw [hw]; exact List.mem_append.mpr (.inl hU)
  have hr : V ∈ W := by rw [hw]; exact List.mem_append.mpr (.inr hV)
  have hn' := (List.nodup_append.mp hd.unique).2.2 _ hU _ hV
  have he' := w.complete U hs V (w.slot hr) hn' a ha' b hb' hg
  obtain ⟨hu',hv'⟩ := w.tree.path_boundary (follows_left hk) (follows_right hk)
    hp hq' ha hd.unique hU hV he'
  subst U; subst V
  exact ⟨a,ha',b,hb',hu,hv,hg⟩
end Line
end ConstrainedForest.Instance.TrailSystem
