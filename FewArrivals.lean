import OutsideLoads
/-! At most two occupied children suffice for the common pass and for a nonparticipating parent. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (q : Branch I.n)

def occupiedKids (xs : List (Link I)) := q.kids.filter (attached xs q)
def AvoidsTwo (m : Branch I.n → Law (Draw I)) (p : Rat) :=
  ∀ xs : List (Link I), (occupiedKids q xs).length ≤ 2 → p ≤ chance q m xs

variable {H d M L q} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {x : Draw I} {xs es : List (Link I)} {P : Position I} {v : Assignment I}
    {m : Branch I.n → Law (Draw I)} {y : I.Point}
variable {w z W C F : Rat} {a : I.Cut → Bool} {D : Branch I.n → Book I.n}
    {b : Law (Draw I)} {s : I.Site} {N : Decomposer (Link I)}

variable {p : Rat}
theorem occupied_size (q : Branch I.n) (xs : List (Link I)) :
    ((occupiedKids q xs).length:Rat) = occupied xs q := (rs_ind _ _).symm

theorem chance_nn (hv : (m q).Valid) (xs : List (Link I)) :
    0 ≤ chance q m xs := hv.lower (fun _ _ => ind_nonneg _)

theorem avoid_line (hq : q.Legal) (hv : (m q).Valid) (hp : 0 ≤ p)
    (ha : AvoidsTwo q m p) (xs : List (Link I)) :
    3*p ≤ 3*chance q m xs+p*arrivals xs q.top := by
  have ho := occupied_arrivals (xs:=xs) hq
  rw [← occupied_size] at ho
  by_cases he : (occupiedKids q xs).length ≤ 2
  · have ht := ha xs he
    have := Rat.mul_nonneg hp (Rat.le_trans Rat.natCast_nonneg ho)
    grind
  · have ht : (3:Rat) ≤ ((occupiedKids q xs).length:Rat) := by
      exact_mod_cast (show 3 ≤ (occupiedKids q xs).length by omega)
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans ht ho) hp
    have := chance_nn hv xs
    grind

theorem two_probability (h : ∀ r ∈ L, (m r).Valid) (hq : q.Legal) (hQ : q ∈ L)
    (hp : 0 ≤ p) (ha : AvoidsTwo q m p)
    (he : 4*(outsideLaw L q m).mean (fun xs => arrivals xs q.top) ≤ 9) :
    p/4 ≤ earnedProb L q m := by
  rw [probability_eq]
  have hh := (exterior_valid h q).lower
    (f:=fun xs => 3*chance q m xs+p*arrivals xs q.top)
    (fun i _ => avoid_line hq (h _ hQ) hp ha i.val)
  rw [mean_add,mean_smul,mean_smul] at hh
  have := Rat.mul_le_mul_of_nonneg_left he hp
  apply Rat.le_of_mul_le_mul_right _ (by decide +kernel : (0:Rat)<4)
  rw [Rat.div_mul_cancel (by decide +kernel)]
  grind
end ConstrainedForest.Instance.TrailSystem
