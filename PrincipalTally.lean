import PrincipalCredit
/-! Sum the signed correction before passing to capacity on the original graph. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem.Palette
open Paint Kruskal BSet FG FourWay Strata Off
variable {I : Instance} 
    {A : Palette I (Color 2)} {H : I.TrailSystem} {d : Table I.n}
    {p : Trail I} {q : Tile I} {j k : Key I} {y : I.Point} {v : Pin I}
    {w : (Color 2) → (Color 2) → Rat} {L : Book I.n} {a : I.Cut → Bool} {M : Engine I}
    {U : I.Cut} {D : Gates I} {n : Nat} {r : Branch I.n} {Z : Fin 2 → I.Cut}

variable {J : List (Key I)} {R : Key I → Trail I → Rat} {s : I.Site}

variable (h : A.Fits H d w) (hc : H.Placed d y) (hp : p ∈ H.G) (hq : q ∈ H.tiles d p)

namespace Principal
variable (g : A.Principal H d J R) (hf : A.Fits H d ink)
include g hf
include hc hp in
theorem response_bound :
    A.response H d none ink p ≤ A.forecast H d none ink p +
    5*(A.total H d p+A.damage H d p)+rs J (fun j => A.credit H d R j p)+leakage H p := by
  by_cases he : ∃ j ∈ J, H.green d j p=true
  · obtain ⟨j,hj,hg⟩ := he
    obtain ⟨k,_,hk⟩ := Placed.own_key hp (green_iff.mp hg).2.1
    have hh := g.selected hc hp hf hj hg hk
    have hx := discount_nonpos (I:=I) (A.base H d) none (plain (Color 2)).toTest H.K p.marks
    obtain ⟨ha,hb⟩ := label_iff.mp hk
    have ht : H.anyGreen d p=true := List.any_eq_true.mpr ⟨j,g.groups j hj,hg⟩
    simp only [response,forecast,ht,if_true,target,ha,hb,shade,Option.elim,leakage,touch,up,
      BSet.all,bne_self_eq_false,ind_false]
    grind
  have hu : rs J (fun j => A.credit H d R j p)=0 :=
    rs_eq_zero (fun j hj => g.zero_credit hp hj (fun hh => he ⟨j,hj,hh⟩))
  rw [hu,Rat.add_zero]
  exact (show ∀ x a b c e : Rat, 0≤c → x≤a+5*b+3*c+e → x≤a+5*(b+c)+e by intros;grind)
    _ _ _ _ _ (A.damage_nn _ _ _) (hf.signed none hc hp (plain (Color 2)).toTest)

theorem lift (hs : s.Good) (hr : Reduction (I.copyGraph H.K s.y) H.G (marked H.P))
    (hc : H.Placed d s.y) :
    A.actual H d none ink s.scaled ≤ A.prescribed H none ink + 5*A.error H d +
      rs J (fun j => I.copySize * rs H.G (A.credit H d R j)) + (I.capY s.scaled H.K-H.r₀) := by
  have hh := rs_mono (xs:=H.G) (fun _ hp => g.response_bound hc hp hf)
  rw [rs_add,rs_add,rs_add,rs_smul,rs_add,rs_swap H.G J] at hh
  have ht := Rat.mul_le_mul_of_nonneg_left hh (Rat.le_of_lt I.copy_pos)
  rw [Rat.mul_add,Rat.mul_add,Rat.mul_add,loss_identity hs hr,
    ←Rat.mul_assoc I.copySize 5,Rat.mul_comm I.copySize 5,Rat.mul_assoc 5 I.copySize,
    Rat.mul_add I.copySize (rs H.G (A.total H d)), A.tally,←rs_smul J] at ht
  apply Rat.le_trans (to_original none hs hr hc A (plain (Color 2)))
  apply Rat.le_trans ht
  exact Rat.add_le_add_right.mpr (Rat.add_le_add_right.mpr
    (Rat.add_le_add_right.mpr (forecast_le none A H d (plain (Color 2)))))
end Principal
end ConstrainedForest.Instance.TrailSystem.Palette
