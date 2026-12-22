import TraceOrigin
/-! Every link of the ordinary source crosses the split, and it accounts for the entire initial value. -/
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

theorem origin_iff (hq : q ∈ H.ordList L a) (p l : Node I.n) :
    hitInside q.top (H.splitLabel d M L a S q) p l = q.owns p l := by
  apply Bool.eq_iff_iff.mpr
  rw [hitInside_iff]
  have hl := t.ord_legal hq
  constructor
  · rintro ⟨hx,hy,hn⟩
    cases p with
    | none => contradiction
    | some x =>
      cases l with
      | none => contradiction
      | some y =>
        obtain ⟨U,hu,hx'⟩ := hl.covers x hx
        obtain ⟨V,hv,hy'⟩ := hl.covers y hy
        refine hl.owns_of hu hv ?_ hx' hy'
        rintro rfl
        exact hn (t.rep_constant hq hu _ (mem_verts.mpr hx') _ (mem_verts.mpr hy'))
  · intro he
    obtain ⟨hx,hy⟩ := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp he).1
    refine ⟨hx,hy,?_⟩
    obtain ⟨x,y,A,B,rfl,rfl,ha,hb,hne,hx',hy'⟩ := hl.endpoints he
    obtain ⟨U,hu,V,hv,hne',ht,hf⟩ := t.child_colors hq
    change H.splitLabel d M L a S q x ≠ H.splitLabel d M L a S q y
    have hw : ∀ {D}, D ∈ q.kids → D=U ∨ D=V := fun hh => two_exhaust (Nat.le_of_eq (t.ord_len hq)) hu hv hne' hh
    rcases hw ha with rfl|rfl <;> rcases hw hb with rfl|rfl
    · contradiction
    · rw [ht x hx',hf y hy'];decide
    · rw [hf x hx',ht y hy'];decide
    · contradiction

theorem origin (hq : q ∈ H.ordList L a) : H.plainTrace d M L a S q q.top=0 := by
  unfold plainTrace internalCut nodeMass Strata.load
  simp only [t.origin_iff hq,show ∀ z : Rat, z-z=0 by intros;grind]

include h
omit t in
theorem trace_mono (hs : sub A B) :
    H.plainTrace d M L a S q A ≤ H.plainTrace d M L a S q B := by
  unfold plainTrace
  exact (show ∀ x y z : Rat, x ≤ y → x-z ≤ y-z by intros;grind) _ _ _ (h.internal_mono hs)
theorem trace_nn (hq : q ∈ H.ordList L a) (hs : sub q.top A) :
    0 ≤ H.plainTrace d M L a S q A := by
  rw [←t.origin hq]
  exact trace_mono h hs

end Sampled
end ConstrainedForest.Instance.TrailSystem
