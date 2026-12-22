import ShapeRealization
/-! Prescribed trees have exactly rank-many links, with all slot marginals preserved. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n)

variable {H d M q} {r : Branch I.n} {A B C : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {L : Book I.n} {U V : Position I}
    {G T : FG.Graph I.Cut} {v : FG.Edge I.Cut} {t p j w : Rat}
    {g : FG.Edge I.Cut → Link I} {xs : List (Link I)} 

namespace Supply
variable (u : H.Supply d M q t G) (hp : Pendant q.kids G U)
include u hp

theorem figure_size {i : ConstrainedForest.Outcome (List (Link I))}
    (hi : i ∈ H.figure d M q G U) : (i.val.length:Rat)+1 = q.k := by
  obtain ⟨g,_,he,_⟩ := u.projected hp hi
  rw [he,List.length_map,Branch.k]
  exact_mod_cast hp.shape_size

theorem figure_cost (f : Link I → Rat) :
    (H.figure d M q G U).mean (fun x => rs x f) =
      rs (H.localList d M q) (fun i => H.figureMass d M q G U i*f i) := by
  have hv : ∀ v ∈ shape q.kids G U, (H.slotLaw d M q v).Valid :=
    fun _ he => u.valid (hp.shape_edge _ he)
  rw [figure,Law.mean_realize hv]
  simp only [u.mean,figureMass,←rs_mul]
  rw [rs_swap]

theorem figure_cap (he : e ∈ H.localList d M q) :
    0 ≤ H.figureMass d M q G U e ∧ t*H.figureMass d M q G U e ≤ q.k*e.rate H := by
  have hh := fun v hv => u.rate_cap (v:=v) (hp.shape_edge _ hv) he
  refine ⟨rs_nonneg fun _ hv => (hh _ hv).1,?_⟩
  rw [figureMass,←rs_smul]
  apply Rat.le_trans (rs_mono fun _ hv => (hh _ hv).2)
  rw [rs_const]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
    (show (shape q.kids G U).length ≤ q.kids.length by have := hp.shape_size; omega)) (u.rates _ he)

theorem figure_total :
    rs (H.localList d M q) (H.figureMass d M q G U) = q.k-1 := by
  have ht := u.figure_cost hp (fun _ => 1)
  simp only [Rat.mul_one,rs_const] at ht
  have hv : (H.figure d M q G U).Valid := Law.valid_realize _ _ _
  rw [←ht,←hv.constant (q.k-1)]
  apply Law.mean_congr
  intro i hi
  exact (show ∀ a b : Rat, a+1=b → a=b-1 by intros; grind) _ _ (u.figure_size hp hi)

end Supply
end ConstrainedForest.Instance.TrailSystem
