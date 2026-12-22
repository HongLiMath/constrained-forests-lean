import InkRows
/-! The three-cut contradiction from the tested rows and the initial hierarchy estimates. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

open FG
namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h hi

theorem prohibit (ht : I.Tested s.y (H.inkRows d M))
    (ha : IsBlock H.P (H.sourceBook L a) A) (hs : ∀ i, sub (X i) A) (hd : Paint.apart X)
    (hw : H.Drawn d M L a S X A Q) (hn : Q.length ≤ 3)
    (he : ∀ q ∈ Q, H.augTrace d M L a S q A ≤ traceLimit)
    (h0 : I.f (X 0)=true) (h1 : I.f (X 1)=true) (h2 : I.f (cup (X 0) (X 1))=true)
    (hb : ∀ i, H.bar d M (X i) ≤ 2+4*traceLimit+5*uPower 90)
    (hc : H.bar d M (cup (X 0) (X 1)) ≤ 2+4*traceLimit+5*uPower 90) : False := by
  have hx : H.Marking d M X := by
    refine ⟨hd,?_⟩
    intro i
    apply h.placed.bar_small h.ready (sub_trans (hs i) (t.joined.subset_block ha))
    · apply need_live
      have hh : i=0 ∨ i=1 := by omega
      rcases hh with rfl|rfl <;> assumption
    · exact Rat.le_trans (hb _) trace_room
  have h₃ := h.palette_check hx (inkTest ht hx) h0 h1 h2
  exact ink_impossible trace_tiny (up_tiny (by decide : 0 < 90)) (Rat.le_of_lt chi_pos)
    h.overhead_nn (Rat.le_trans (t.prepared.source_input h hi).overhead slack_bounds.2.2.2.1)
    (hb 0) (hb 1) hc (t.ink_light h hw hx hn he ha hs) (surplus_two _) hx.third h₃
#print axioms prohibit

end Sampled
end ConstrainedForest.Instance.TrailSystem
