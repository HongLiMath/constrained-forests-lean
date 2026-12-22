import OffPiece
/-! Each request lies inside one child of its serving group. The other child misses the outer side of the other service. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

open Paint
variable {colors₀ : Fin 2 → I.Cut} {r₁ r₂ w : Branch I.n} {y₀ y₁ : I.Vertex}

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M)) (hn : ConvexRecovery N)
include t

theorem serving_senior (ho : o ∈ H.keptPosts d M L a j S)
    (hp : H.Partners d M L a j o r v) : superior o.child r=true := by
  have hh := (post_iff.mp (retained_post ho)).1
  rcases hp.2 with ⟨rfl,_⟩|⟨_,rfl⟩
  · exact (senior_iff.mp (t.parent_senior hh)).2
  exact (senior_iff.mp (t.lead_senior hh hp.1)).2

theorem serving_child (ho : o ∈ H.keptPosts d M L a j S)
    (hp : H.Partners d M L a j o r v) : ∃ B ∈ r.kids, sub o.child B := by
  have hh := (post_iff.mp (retained_post ho)).1
  by_cases he : o.parent=r
  · subst r;exact ⟨_,post_kid (retained_post ho),sub_refl _⟩
  have hr := (ordinary_iff.mp (serving_ord ho hp).1).1
  obtain ⟨hm,ha⟩ := rises_iff.mp hh
  obtain ⟨B,hb,hs⟩ := t.joined.descendant hm hr he
    (t.superior_above hr hm ha (t.serving_senior ho hp))
  exact ⟨B,hb,sub_trans (t.joined.step_sub hh) hs⟩

theorem off_avoid (ho : o ∈ H.keptPosts d M L a j S)
    (hp : H.Partners d M L a j o v r) (he : r.owns (some x) (some z)=true)
    (hx : o.child x=true) : H.offPiece d M L a S o v z=false := by
  have hm := partner_swap hp
  have hr := (serving_ord ho hm).1
  have hs := t.upstream_of_external (post_bright (retained_post ho)).block
    (ordinary_iff.mp hr).1 (superior_iff.mp (t.serving_senior ho hm)).2
  obtain ⟨B,hb,hd⟩ := t.disjoint_child hr hs
  have h1 : B x=false := disj_symm hd x hx
  have h2 : B x ≠ B z := binary_port (t.ord_legal hr) (t.ord_len hr) hb he
  have h3 : B z=true := by cases hz : B z <;> grind
  have hu := (ordinary_iff.mp hr).1
  have hc := t.off_block (serving_ord ho hp).1 (.inr ⟨_,hu,hb⟩) (t.serving_cross ho hp) hd
  have hm' : B (repEdge M S r).1 ≠ B (repEdge M S r).2 :=
    binary_port (t.ord_legal hr) (t.ord_len hr) hb (t.rep_owner hr)
  have h4 := t.off_other ho hp
  have h5 := sub_trans ((t.ord_legal hr).below _ hb) (t.joined.member _ hu).1
  have h6 : ∀ y, B y=true → H.offPiece d M L a S o v z=H.offPiece d M L a S o v y := by
    intro y hy
    rw [offPiece,wing,wing,h5 _ h3,h5 _ hy,hc _ (mem_verts.mpr h3) _ (mem_verts.mpr hy)]
  cases hz : B (repEdge M S r).1 with
  | true => exact (h6 _ hz).trans h4.1
  | false =>
    have hz' : B (repEdge M S r).2=true := by cases hh : B (repEdge M S r).2 <;> grind
    exact (h6 _ hz').trans h4.2

end Sampled
end ConstrainedForest.Instance.TrailSystem
