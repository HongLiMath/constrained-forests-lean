import KidPainting
/-! Sum the child charges and pay for the groups at the region using their full tables. -/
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
include g t h

theorem kid_total (hw : H.Drawn d M L a S X v.top R)
    (hx : H.Marking d M X) (hn : R.length ≤ 3) :
    rs v.kids (H.blockPaint d M L a X) ≤ 6*χ+6*traceLimit := by
  have hl := (t.joined.member _ g.regional).2.1
  have hc : ∀ q ∈ R, q.Legal ∧ q.Under v := by
    intro q hq
    obtain ⟨A,ha,hA⟩ := g.low _ hq
    exact ⟨t.ord_legal (g.ord _ hq),A,ha,(low_iff.mp hA).2.1⟩
  have he := rs_mono (fun A ha => g.kid_paint t h ha hw hx hn)
  rw [rs_smul,hl.all_counts hc] at he
  have hu : (R.length:Rat) ≤ 3 := by exact_mod_cast hn
  have hp := Rat.mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*χ+2*traceLimit from
    (by have := trace_pos;have := chi_pos;grind))
  exact Rat.le_trans he (Rat.le_trans hp
    ((show ∀ a b : Rat, (2*a+2*b)*3 ≤ 6*a+6*b by intros;grind) _ _))

theorem full_paint (hx : H.Marking d M X) :
    H.sourcePaint d M L a X v ≤ loadOn (H.regionVector d M L a false v) (X 0) +
      loadOn (H.regionVector d M L a false v) (X 1) := by
  rw [vector_load,vector_load]
  apply Rat.le_trans _ ((show ∀ a b c d : Rat, 0 ≤ a → 0 ≤ c → b+d ≤ a+b+(c+d) by
    intros;grind) _ _ _ _ ((t.direct_legal h g.regional false).load _)
      ((t.direct_legal h g.regional false).load _))
  rw [←rs_add,sourcePaint]
  apply rs_mono
  intro j hj
  rw [←tracked_ink]
  apply paint_table h.ready
  intro i
  exact (h.placed.full_table h.ready (atSource_iff.mp hj).1).cover _ (hx.small i)

theorem region_ink (hw : H.Drawn d M L a S X v.top R) (hx : H.Marking d M X)
    (hn : R.length ≤ 3) (hs : ∀ i, sub (X i) v.top)
    (hc : ∀ i, loadOn (H.regionVector d M L a false v) (X i) ≤ 1/64) :
    H.paintTotal d M X ≤ 6*χ+6*traceLimit+1/32 := by
  apply Rat.le_trans (t.paint_support h (t.joined.is_block g.regional) hs)
  rw [blockPaint,t.joined.all_children g.regional]
  exact price_add (g.kid_total t h hw hx hn)
    ((show ∀ x a b : Rat, x ≤ a+b → a ≤ 1/64 → b ≤ 1/64 → x ≤ 1/32 by intros;grind)
      _ _ _ (g.full_paint t h hx) (hc 0) (hc 1))
#print axioms region_ink

end Gathered
end ConstrainedForest.Instance.TrailSystem
