import RegionSum
/-! The inventory is attributed once across temporary regions, with the original price of each edge. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (q : Branch I.n) (z : Rat)

def nominal := H.localSpend d M q (Link.price H d)
def trialBase := if a q.top then q.tax id else H.nominal d M q

variable {H d M L a q z} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {W C F w : Rat} {b : I.Cut → Bool}
    {D : Branch I.n → Book I.n}

theorem region_spend (hc : H.Coarse d L) (M : Engine I) (a : I.Cut → Bool)
    (f : Link I → Rat) :
    rs (regions H.P L a) (fun q => H.localSpend d M q f) =
      rs L (fun q => H.localSpend d M q f) := by
  simp only [localSpend,localList,rs_filter]
  rw [rs_swap (regions H.P L a) (H.inventory d M)
    (fun q e => ind (e.localAt q) * (e.rate H*f e)),rs_swap L (H.inventory d M)
    (fun q e => ind (e.localAt q) * (e.rate H*f e))]
  apply rs_congr
  intro e _
  rw [rs_mul,rs_mul]
  exact congrArg (· * (e.rate H*f e)) (History.regions_owner hc a e.src e.dst)

theorem region_price (hc : H.Coarse d L) (M : Engine I) (a : I.Cut → Bool) :
    rs (regions H.P L a) (H.trialBase d M a) = rs L (H.trialBase d M a) :=
  History.regional_sum hc (f:=fun q => q.tax id) (g:=H.nominal d M)
    (region_spend hc M a (Link.price H d))

theorem nominal_eq (hc : H.Coarse d L) (hq : q ∈ L) (M : Engine I) :
    H.nominal d M q = q.p * Strata.load (H.market d M) q := by
  rw [nominal,localSpend,← H.local_load,← rs_smul]
  apply rs_congr
  intro e he
  rw [(local_fee hc hq (List.mem_filter.mp he).2).1,Rat.mul_comm]
end ConstrainedForest.Instance.TrailSystem
