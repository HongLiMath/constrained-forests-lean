import InteriorBlocks
/-! Track the original blocks from the boundary child up to a regional source. -/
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

open Prepared
variable {G : Graph I.Vertex}
variable {w : Hop I.n} {y' x' z' : I.Vertex} {l' j' : Key I}

theorem prior_block (hv : v ∈ H.sourceBook L a) : IsBlock H.P L v.top := by
  rw [t.prepared.source_eq] at hv
  obtain ⟨r,hr,_,rfl⟩ := in_squash.mp hv
  exact t.prepared.history.is_block (q:=r) hr

theorem prior_child (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q) :
    IsBlock H.P L o.child := by
  obtain ⟨hv,ha,hs⟩ := ascent_iff.mp ho
  obtain ⟨r,hr,he⟩ := t.joined.block_head (.inr ⟨_,hv,ha⟩) (ordinary_iff.mp hq).1 hs
  rw [←he]
  exact t.prior_block hr

theorem intermediate (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q)
    (hf : sourceFlag L a o.parent.top=false)
    (hr : r ∈ L) (hs : sub o.child r.top) (hu : sub r.top o.parent.top) (hn : o.child ≠ r.top) :
    r ∈ hiddenBook L a := by
  obtain ⟨hv,ha,hs'⟩ := ascent_iff.mp ho
  refine hidden_iff.mpr ⟨hr,Bool.eq_false_iff.mpr fun he => ?_⟩
  have ha' := t.prepared.present hr he
  have hne : r ≠ o.parent := by
    intro heq
    have hx := (t.prepared.flag hr).trans he
    rw [heq,hf] at hx
    contradiction
  obtain ⟨x,hx⟩ := (t.ord_legal hq).nonempty
  have ht := t.joined.inside_slot ha' hv hne hu ha ⟨x,hs _ (hs' _ hx),hs' _ hx⟩
  exact hn (BSet.ext fun _ => ⟨hs _,ht _⟩)

theorem next_hidden (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q)
    (hf : sourceFlag L a o.parent.top=false)
    (hb : IsBlock H.P L B) (hs : sub o.child B) (hu : sub B o.parent.top) (hn : o.child ≠ B) :
    ∃ r ∈ hiddenBook L a, r.top=B ∧ ∃ A ∈ r.kids, sub o.child A ∧ card A < card B := by
  have hq' := (t.original_ord hq).1
  have ht := (ascent_iff.mp ho).2.2
  have hl := t.prepared.history
  obtain ⟨r,hr,rfl⟩ := hl.block_head hb hq' (sub_trans ht hs)
  obtain ⟨A,ha,hw⟩ := hl.one_lower (t.prior_child hq ho) hq' ht hr hs hn
  have hm := (hl.member _ hr).2.1
  exact ⟨_,t.intermediate hq ho hf hr hs hu hn,rfl,_,ha,hw,hm.smaller hm.many ha⟩

end Sampled
end ConstrainedForest.Instance.TrailSystem
