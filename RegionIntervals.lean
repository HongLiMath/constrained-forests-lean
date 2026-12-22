import RegionTest
/-! The end-to-end middle part controls the two adjacent middle intervals of a triple. -/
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
theorem start_code (hq : q ∈ R) :
    H.Encoded d M L a S v.top R (H.nearEnd d M L a S v x q) :=
  flank_code (flank_iff.mpr ⟨q,hq,_,rfl⟩)

omit g t in
theorem interval_code (hq : q ∈ R) (hr : r ∈ R) :
    H.Encoded d M L a S v.top R (H.intervalAt d M L a S v x q r) :=
  (start_code hr).differs (start_code hq)

omit g t in
theorem intervals (hs : sub (H.nearEnd d M L a S v x q) (H.nearEnd d M L a S v x r))
    (hk : sub (H.nearEnd d M L a S v x r) (H.nearEnd d M L a S v x u)) :
    disj (H.intervalAt d M L a S v x q r) (H.intervalAt d M L a S v x r u) ∧
      cup (H.intervalAt d M L a S v x q r) (H.intervalAt d M L a S v x r u)=
        H.intervalAt d M L a S v x q u := Lit.three_intervals hs hk

omit g t in
theorem interval_parts (hc : cup U V=Z) : sub U Z ∧ sub V Z := by
  subst Z
  constructor
  · intro i hi;simp [cup,hi]
  · intro i hi;simp [cup,hi]

omit g t in
theorem arrival_part (h : H.Arena d M s) (hs : sub U V) (he : 100*H.arrival d M A V ≤ 1) :
    100*H.arrival d M A U ≤ 1 :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (h.arrival_mono hs) (by decide +kernel)) he

include h hi ht
theorem pair_exclude (hn : R.length ≤ 3) (hd : disj U V)
    (hu : H.Encoded d M L a S v.top R U) (hv : H.Encoded d M L a S v.top R V)
    (h0 : I.f U=true) (h1 : I.f V=true) (h2 : I.f (cup U V)=true)
    (hU : H.bar d M U ≤ 2+2*traceLimit+2*uPower 90+1/64+1/100)
    (hV : H.bar d M V ≤ 2+2*traceLimit+2*uPower 90+1/64+1/100)
    (hW : H.bar d M (cup U V) ≤ 2+2*traceLimit+2*uPower 90+1/64+1/100)
    (hA : loadOn (H.regionVector d M L a false v) U ≤ 1/64)
    (hB : loadOn (H.regionVector d M L a false v) V ≤ 1/64) : False := by
  apply g.no_triple t h hi ht (hu.duo_support hv) (duo_apart hd)
    (hu.both hv fun _ hq => ⟨g.ord _ hq,g.below t hq⟩)
    hn _ h0 h1 h2 (twin_bound hU hV) hW
  intro i
  unfold duo
  split <;> assumption

end Gathered
end ConstrainedForest.Instance.TrailSystem
