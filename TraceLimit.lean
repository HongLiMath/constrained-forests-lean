import DrawnCharge
/-! A single small threshold suffices for all three color tests. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

def traceLimit := halfPow 18

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

open FG
namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

omit t h in
theorem trace_pos : 0 < traceLimit := hp_pos _
omit t h in
theorem trace_tiny : 10000*traceLimit ≤ 1 := by decide +kernel
omit t h in
theorem trace_quarter : 4*traceLimit ≤ 1 :=
  (show ∀ t : Rat, 10000*t ≤ 1 → 4*t ≤ 1 by intros;grind) _ trace_tiny
omit t h in
theorem trace_room : 2+4*traceLimit+5*uPower 90 ≤ 11/5 :=
  (show ∀ t u : Rat, 10000*t ≤ 1 → 1000000000*u ≤ 1 → 2+4*t+5*u ≤ 11/5 by
    intros;grind) _ _ trace_tiny (up_tiny (by decide))

theorem ink_light (hw : H.Drawn d M L a S X A Q) (hx : H.Marking d M X)
    (hn : Q.length ≤ 3) (ht : ∀ q ∈ Q, H.augTrace d M L a S q A ≤ traceLimit)
    (ha : IsBlock H.P (H.sourceBook L a) A) (hs : ∀ i, sub (X i) A) :
    H.paintTotal d M X ≤ 6*χ + 6*traceLimit := by
  have hk : ((cutPairs Q).length:Rat) ≤ 3 := by exact_mod_cast cutPairs_count hn
  have hb : (Q.length:Rat) ≤ 3 := by exact_mod_cast hn
  have hu := rs_mono ht
  rw [rs_const] at hu
  have hv := Rat.le_trans hu (Rat.mul_le_mul_of_nonneg_right hb (Rat.le_of_lt trace_pos))
  have hh := Rat.mul_le_mul_of_nonneg_left hk (Rat.le_of_lt chi_pos)
  have hl := le_lt hv ((show ∀ t : Rat, 10000*t ≤ 1 → 3*t < 1 by
    intros;grind) _ trace_tiny)
  exact (show ∀ v t x r m : Rat, v ≤ 2*x*r+2*m → x*r ≤ x*3 →
    m ≤ 3*t → v ≤ 6*x+6*t by intros;grind)
    _ _ _ _ _ (t.drawn_total h hw hx hl ha hs) hh hv

end Sampled
end ConstrainedForest.Instance.TrailSystem
