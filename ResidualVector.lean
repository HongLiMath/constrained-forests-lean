import InsideDensity
/-! All internal-set inequalities for the residual vector, including single-class sets and the whole parent. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n)

variable {H d M q} {r : Branch I.n} {A B C : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {L : Book I.n} {U V : Position I}
    {G T : FG.Graph I.Cut} {v : FG.Edge I.Cut} {t p j w : Rat}
    {g : FG.Edge I.Cut → Link I} {xs : List (Link I)}

open Cuts Allocation

def ratio (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (q : Branch I.n) :=
  density (H.pairMass d M) q.kids

theorem density_after {α : Type} {Y : List α} {a ρ : Rat} (ht : a+j ≤ ρ)
    (hu : ρ ≤ 2) (hp : 0 < p) (hs : 2*((Y.length:Rat)*p) ≤ j) :
    a ≤ ρ*Law.remainder Y p := by
  have hn := Rat.mul_nonneg (Rat.natCast_nonneg (a:=Y.length)) (Rat.le_of_lt hp)
  have := Rat.mul_le_mul_of_nonneg_right hu hn
  unfold Law.remainder
  grind

variable {Y : List (Request I)} {F : Request I → Link I → Rat}

theorem Placed.vector (h : H.Placed d y) (hm : H.Ready M) (hl : q.Legal)
    (ha : Reserve (H.localList d M q) (Link.rate H) Y p q.k t (H.ratio d M q) F)
    (hg : Room (H.pairMass d M) q.kids j) (hs : 2*((Y.length:Rat)*p) ≤ j) :
    (ends M).SpanningVector q.top q.classes (H.localList d M q)
      (residual (Link.rate H) Y p (H.ratio d M q) F) := by
  refine ⟨ha.feasible,ha.rank.trans (by rw [hl.rank_eq]),?_⟩
  intro A hc hv
  obtain ⟨U,hu,hn,rfl⟩ := hl.closed_children hc hv
  rw [hl.rank_part hu]
  by_cases hh : 2 ≤ U.length
  · by_cases hx : U.length < q.kids.length
    · have ht := density_after (hg U hu hh hx) ha.upper ha.price hs
      apply ha.inside_bound _ (fun _ _ => ind_nonneg _)
      change (ends M).internal (H.localList d M q) (Link.rate H) (unite U) ≤ _
      rw [h.inner_density hm hl hu hh]
      exact Rat.mul_le_mul_of_nonneg_right ht (by have := cast_many hh; grind)
    · have he := Nat.le_antisymm hu.size (Nat.le_of_not_lt hx)
      rw [he]
      change _ ≤ q.k-1
      rw [← ha.rank]
      apply rs_mono
      intro e he'
      simpa only [Rat.mul_one] using
        Rat.mul_le_mul_of_nonneg_left (ind_le ((ends M).within (unite U) e)) (ha.feasible _ he')
  · cases U with
    | nil => contradiction
    | cons A U =>
      have he : U=[] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at hh; omega)
      subst U
      rw [unite_single,inner_single_zero hl (hu.incl A (by simp))]
      simp
      decide +kernel
#print axioms Placed.vector
end ConstrainedForest.Instance.TrailSystem
