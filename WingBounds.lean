import ContainingBlock
/-! A block containing the representative has near-minimum exterior degree. Both shores are nonempty. -/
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

theorem ord_in (hq : q ∈ H.ordList L a) (ha : IsBlock H.P (H.sourceBook L a) A) :
    sub q.top A ↔ A (repEdge M S q).1=true ∧ A (repEdge M S q).2=true :=
  ⟨fun hs => ⟨hs _ (t.rep_nodes hq).1,hs _ (t.rep_nodes hq).2⟩,
    fun ⟨hx,hy⟩ => t.joined.block_owner ha (ordinary_iff.mp hq).1 (t.rep_owner hq) hx hy⟩

theorem rep_live (hq : q ∈ H.ordList L a) (hs : sub q.top A) (b : Bool) :
    Live (wing A (H.splitLabel d M L a S q) b) := by
  obtain ⟨hx,hy⟩ := t.rep_nodes hq
  cases b with
  | true => exact ⟨_,wing_iff.mpr ⟨hs _ hx,shore_first t.tree (t.rep_mem hq)⟩⟩
  | false => exact ⟨_,wing_iff.mpr ⟨hs _ hy,shore_last t.tree (t.rep_mem hq)⟩⟩

include h
theorem rep_mass (hq : q ∈ H.ordList L a) :
    1-uPower 90 ≤ H.nodeMass d M q ∧ H.nodeMass d M q ≤ 1+uPower 90 := by
  have hh := (t.prepared.ordinary_mass h (ordinary_iff.mp hq).1 (ordinary_iff.mp hq).2).2
  rw [H.local_load,gap_le] at hh
  exact (show ∀ x u y : Rat, x-1 ≤ u ∧ 1-x ≤ u → u ≤ y →
    1-y ≤ x ∧ x ≤ 1+y by intros;grind) _ _ _ hh (Rat.le_trans slack_bounds.1 slack_bounds.2.2.2.1)

theorem outside_lower (hq : q ∈ H.ordList L a)
    (hp : sub A H.P) (hs : sub q.top A) (b : Bool) :
    1-H.plainTrace d M L a S q A-uPower 90 ≤
      H.arrival d M A (wing A (H.splitLabel d M L a S q) b) := by
  have hg := h.placed.bar_lower h.ready (sub_trans (wing_sub _ _ _) hp) (t.rep_live hq hs b)
  rw [wing_degree] at hg
  exact (show ∀ x u m r : Rat, m ≤ 1+u → 2 ≤ x+r → 1-(x-m)-u ≤ r by
    intros;grind) _ _ _ _ (t.rep_mass h hq).2 hg

include hi
theorem contains_bar (hq : q ∈ H.ordList L a)
    (ha : IsBlock H.P (H.sourceBook L a) A) (hs : sub q.top A) :
    H.bar d M A ≤ 2+uPower 90 := by
  obtain ⟨r,hr,rfl⟩ := t.joined.block_head ha (ordinary_iff.mp hq).1 hs
  have hz := (t.prepared.source_bounds h hi hr).2
  rw [Strata.excess,Strata.degree,market_cut] at hz
  exact (show ∀ x u : Rat, x-2 ≤ u → x ≤ 2+u by intros;grind) _ _ hz

end Sampled
end ConstrainedForest.Instance.TrailSystem
