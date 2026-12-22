import IntervalBill
/-! An interval with no exterior tree attachment retains the full prefix color. Its capacity is bounded using the full vector. -/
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
include g t

omit g t in
theorem interval_sub : sub (H.intervalAt d M L a S v x q r) v.top :=
  fun _ hh => wing_sub _ _ _ _ ((Bool.and_eq_true _ _).mp hh).1

theorem region_nonzero (hq : q ∈ R) (hr : r ∈ R)
    (hs : sub (H.nearEnd d M L a S v x q) (H.nearEnd d M L a S v x r))
    (hn : ¬H.SamePrefix d M L a S q r)
    (hp : emptyPort (H.sampleTree d M L a S) v.top (H.intervalAt d M L a S v x q r)=true) :
    I.f (H.intervalAt d M L a S v x q r)=true := by
  have hh := sub_trans (interval_sub (H:=H) (d:=d) (L:=L) (a:=a) (M:=M) (S:=S)
    (q:=q) (r:=r) (x:=x)) (t.joined.member _ g.regional).1
  rw [intervalAt,←Sampled.mix_nested hs] at hp hh ⊢
  have he := t.lift_pair (g.ord _ hq) (g.below t hq) (g.ord _ hr) (g.below t hr) hp
  have hv := mt (fun hz => he.symm.trans hz)
    (show ¬H.need (mixCut (H.splitLabel d M L a S q) (H.splitLabel d M L a S r))=false from hn)
  change ¬H.need _ = false at hv
  cases hw : I.f H.P with
  | true => simp [need,hw] at hv
  | false =>
    unfold nearEnd toward at hh
    rw [need_fixed hw hh] at hv
    exact Bool.not_eq_false _ |>.mp hv

include h
omit g in
theorem low_internal (ha : q ∈ H.lowEdges d M L a S A) :
    H.internalCut d M A (H.splitLabel d M L a S q) ≤ 1+traceLimit+uPower 90 := by
  obtain ⟨ho,_,he⟩ := low_iff.mp ha
  exact (show ∀ x m b u : Rat, x-m ≤ b → m ≤ 1+u → x ≤ 1+b+u by
    intros;grind) _ _ _ _ (Rat.le_trans (t.trace_le h _ _) he) (t.rep_mass h ho).2

theorem region_degree (hq : q ∈ R) (hr : r ∈ R)
    (hs : sub (H.nearEnd d M L a S v x q) (H.nearEnd d M L a S v x r))
    (he : 100*H.arrival d M v.top (H.intervalAt d M L a S v x q r) ≤ 1) :
    H.bar d M (H.intervalAt d M L a S v x q r) ≤ 2+2*traceLimit+2*uPower 90+1/64+1/100 := by
  obtain ⟨A,ha,hl⟩ := g.low _ hq
  obtain ⟨B,hb,hk⟩ := g.low _ hr
  have hu := g.interval_inside t h hq ha (low_iff.mp hl).2.1 hr hb (low_iff.mp hk).2.1
  have hd := Rat.le_trans (t.direct_le_vector h _ false _) (g.interval_load t h hq hr hs)
  rw [t.full_direct g.regional] at hd
  rw [Arena.degree_sub interval_sub]
  exact (show ∀ x y a b c t u : Rat, x ≤ a+(b+c) → a ≤ 1/64 →
    b ≤ 1+t+u → c ≤ 1+t+u → 100*y ≤ 1 → x+y ≤ 2+2*t+2*u+1/64+1/100 by intros;grind)
    _ _ _ _ _ _ _ hu hd (low_internal t h hl) (low_internal t h hk) he

end Gathered
end ConstrainedForest.Instance.TrailSystem
