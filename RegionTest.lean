import RegionInk
/-! The full-table cost and the two low-trace child cuts leave room in the three-part inequality. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

open FG Sampled Planar
variable {R : Book I.n} {u w₀ : Branch I.n}
namespace Gathered
variable (g : H.Gathered d M L a S v x z R) (t : H.Sampled d M L a W S)
    (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M))
include g t h hi ht

omit g t h hi ht in
theorem region_impossible {t u m r a b c p q x : Rat}
    (ht : 10000*t ≤ 1) (hu : 1000000000*u ≤ 1) (_hm : 0 ≤ m) (hr : 0 ≤ r) (hs : m+r ≤ u)
    (ha : a ≤ 2+2*t+2*u+1/64+1/100) (hb : b ≤ 2+2*t+2*u+1/64+1/100)
    (hc : c ≤ 2+2*t+2*u+1/64+1/100)
    (hp : p ≤ 6*m+6*t+1/32) (hq : q=a-2+(b-2)) (hx : 2*x=a+b+c)
    (hl : 4 ≤ x+10*(q+p)+r) : False := by
  grind

theorem no_triple (hs : ∀ i, sub (X i) v.top) (hd : Paint.apart X)
    (hw : H.Drawn d M L a S X v.top R) (hn : R.length ≤ 3)
    (hf : ∀ i, loadOn (H.regionVector d M L a false v) (X i) ≤ 1/64)
    (h0 : I.f (X 0)=true) (h1 : I.f (X 1)=true) (h2 : I.f (cup (X 0) (X 1))=true)
    (hb : ∀ i, H.bar d M (X i) ≤ 2+2*traceLimit+2*uPower 90+1/64+1/100)
    (hc : H.bar d M (cup (X 0) (X 1)) ≤ 2+2*traceLimit+2*uPower 90+1/64+1/100) : False := by
  have hx : H.Marking d M X := by
    refine ⟨hd,?_⟩
    intro i
    apply h.placed.bar_small h.ready (sub_trans (hs i) (t.joined.member _ g.regional).1)
    · apply need_live
      have hh : i=0 ∨ i=1 := by omega
      rcases hh with rfl|rfl <;> assumption
    exact (show ∀ a b c : Rat, a ≤ 2+2*b+2*c+1/64+1/100 → 10000*b ≤ 1 →
      1000000000*c ≤ 1 → a ≤ 11/5 by intros;grind)
      _ _ _ (hb i) trace_tiny (up_tiny (by decide : 0 < 90))
  exact region_impossible trace_tiny (up_tiny (by decide : 0 < 90)) (Rat.le_of_lt chi_pos)
    h.overhead_nn (Rat.le_trans (t.prepared.source_input h hi).overhead slack_bounds.2.2.2.1)
    (hb 0) (hb 1) hc (g.region_ink t h hw hx hn hs hf) (surplus_two _) hx.third
    (h.palette_check hx (inkTest ht hx) h0 h1 h2)
#print axioms no_triple

end Gathered
end ConstrainedForest.Instance.TrailSystem
