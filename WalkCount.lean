import MarkOrientation
/-! The number of selected walks is at most twice the number of attachments plus twice the entering capacity. -/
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

theorem walk_count (hr : r ∈ hiddenBook L a) (ha : A ∈ r.kids) :
    ((H.shortWalks d M L a S r A).length:Rat) ≤
      2*((anchors (H.backupEdges d M r) A).length:Rat)+2*H.bar d M A := by
  obtain ⟨hs,hl,_⟩ := t.prepared.history.member _ (hidden_iff.mp hr).1
  have hv := sub_trans (hl.below _ ha) hs
  obtain ⟨x,hx⟩ := hl.live _ ha
  obtain ⟨κ,hk⟩ := Strata.Projection.witnesses d r A (H.splitLabel d M L a S)
    (H.shortMarks d M L a S r.top A) r
  have ht := (t.project_marks h hr ha).separates (F:=H.oriented d M L a S A x) hk
    (fun _ hi _ hj => t.oriented_laminar hv (hv x hx) hi hj)
    (fun i _ u hu v hw => oriented_pair x i u v hu hw)
  apply ht.count
  intro Z hz hd
  exact h.leaf_sides hz.unique (fun _ _ => oriented_sub) hd fun i hi =>
    t.oriented_mass h hv x (hk i (hz.incl i hi)).1

theorem short_child (hr : r ∈ hiddenBook L a) (ha : A ∈ r.kids) :
    ((H.atKid d M L a S r A).length:Rat) ≤
      4*((anchors (H.backupEdges d M r) A).length:Rat)+4*H.bar d M A := by
  rw [atKid,length_flat_sum]
  have he : (fun w : Hop I.n => (w.path.length:Rat))=fun _ => 2 := by
    funext w
    change ((2:Nat):Rat)=2
    decide +kernel
  rw [he,rs_const]
  exact (show ∀ x a b : Rat, x ≤ 2*a+2*b → x*2 ≤ 4*a+4*b by intros;grind)
    _ _ _ (t.walk_count h hr ha)
#print axioms short_child

end Sampled
end ConstrainedForest.Instance.TrailSystem
