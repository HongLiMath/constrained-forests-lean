import Upstream
/-! Edge-disjoint contributions from any distinct list of exterior sources. -/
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

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M)) (hn : ConvexRecovery N)
include t

theorem entering_bits (hd : R.Nodup) (hr : InSet (H.sourceBook L a) R)
    (ho : ∀ r ∈ R, Upstream r A) (hs : sub U A) (p l : Node I.n) :
    rs R (fun r => ind (r.owns p l && (up U p != up U l))) ≤ ind (lands A U p l) := by
  by_cases hx : ∃ r ∈ R, r.owns p l=true
  · obtain ⟨r,hm,he⟩ := hx
    rw [rs_single hd hm]
    · rw [(ho _ hm).lands_owned hs he,he,Bool.true_and]
      exact Rat.le_refl
    intro u hu hn
    have hz : u.owns p l=false := Bool.eq_false_iff.mpr fun hh =>
      hn (t.joined.unique_owner (hr _ hu) (hr _ hm) hh he)
    simp [hz]
  · apply Rat.le_trans _ (ind_nonneg _)
    apply (show ∀ z : Rat, z=0 → z ≤ 0 by intros;grind)
    apply rs_eq_zero
    intro r hm
    have hz : r.owns p l=false := Bool.eq_false_iff.mpr fun hh => hx ⟨_,hm,hh⟩
    simp [hz]

include h
theorem entering_sources (hd : R.Nodup) (hr : InSet (H.sourceBook L a) R)
    (ho : ∀ r ∈ R, Upstream r A) (hs : sub U A) :
    rs R (fun r => H.sourceCut d M r U) ≤ H.arrival d M A U := by
  unfold sourceCut arrival
  rw [←eval_sum (H.market d M) R (fun x y r => ind (r.owns x y && (up U x != up U y)))]
  apply rs_mono
  intro i he
  exact Rat.mul_le_mul_of_nonneg_left (t.entering_bits hd hr ho hs i.x i.y)
    ((h.placed.market_ok h.ready).nn i he)

theorem outside_two (hq : q ∈ H.sourceBook L a) (hr : r ∈ H.sourceBook L a) (hne : q ≠ r)
    (ha : Upstream q A) (hb : Upstream r A) (hs : sub U A) :
    H.sourceCut d M q U+H.sourceCut d M r U ≤ H.arrival d M A U := by
  have hx := t.entering_sources h (R:=[q,r]) (by simp [hne]) (by simp [InSet,hq,hr])
    (by simp [ha,hb]) hs
  rwa [rs_cons,rs_cons,rs_nil,Rat.add_zero] at hx

theorem total_sources (A : I.Cut) :
    rs (H.sourceBook L a) (fun r => H.sourceCut d M r A) ≤ H.bar d M A := by
  have hs := t.all_source_cuts h H.P A
  have he : ∀ f, branchSum (H.sourceBook L a) H.P f = rs (H.sourceBook L a) f := by
    intro f
    exact rs_congr fun _ hr => if_pos (covered_iff.mpr (t.joined.member _ hr).1)
  rw [he] at hs
  apply Rat.le_trans hs
  rw [←market_cut]
  apply rs_mono
  intro i hi
  apply Rat.mul_le_mul_of_nonneg_left _ ((h.placed.market_ok h.ready).nn i hi)
  apply ind_mono
  intro hx
  exact ((Bool.and_eq_true _ _).mp hx).2

end Sampled
end ConstrainedForest.Instance.TrailSystem
