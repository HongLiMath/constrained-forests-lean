import ArrivalLines
/-! Averaging the two deterministic lines. No conditioning on a zero-probability event is needed. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {m : Branch I.n → Law (Draw I)} {G : FG.Graph I.Cut}
    {b : Law (List (Link I))} {xs es : List (Link I)} {x : Draw I}
    {p w z : Rat} {D : Branch I.n → Book I.n}

variable {l : Law (Draw I)} {Z : I.Cut} {t : Rat}

theorem linear_binary {α : Type} {μ : Law α} (hb : μ.Valid)
    (U f c : α → Rat) (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hu : μ.mean U ≤ 1+6*t) (hf : μ.mean f ≤ 1-100*t)
    (hc : ∀ x, p*t*(2-U x-f x) ≤ c x) :
    p*t*t ≤ μ.mean c := by
  have hh := hb.mono (f:=fun x => p*t*(2-U x-f x)) (g:=c) (fun i _ => hc i.val)
  rw [mean_smul,mean_sub,mean_sub,hb.constant] at hh
  have he : t ≤ 2-μ.mean U-μ.mean f := by grind
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left he (Rat.mul_nonneg hp ht)) hh

theorem linear_leaf {α : Type} {μ : Law α} (hb : μ.Valid)
    (U c : α → Rat) (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hu : μ.mean U ≤ 1-100*t) (hc : ∀ x, p*p*(1-U x) ≤ c x) :
    p*p*t ≤ μ.mean c := by
  have hh := hb.mono (f:=fun x => p*p*(1-U x)) (g:=c) (fun i _ => hc i.val)
  rw [mean_smul,mean_sub,hb.constant] at hh
  have he : t ≤ 1-μ.mean U := by grind
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left he (Rat.mul_nonneg hp hp)) hh

theorem leaf_zero (hl : q.Legal) (hq : (m q).Valid) (hv : (m v).Valid)
    (hp : 0 ≤ p) (hs : Promised q m p G) (hg : Escapes q G 1)
    (hh : p ≤ (m v).event (fun x => decide (arrivals x.full q.top=1)))
    (he : arrivals xs q.top=0) : p*p ≤ withParent q m v xs := by
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hh hp)
  rw [Law.event,←mean_smul]
  apply hv.mono
  intro i _
  by_cases ha : arrivals i.val.full q.top=1
  · rw [decide_eq_true ha,ind_true,Rat.mul_one]
    apply few_chance hl hs hg
    rw [arrivals_append,he,ha,Rat.zero_add];exact Rat.le_refl
  · rw [decide_eq_false ha,ind_false,Rat.mul_zero]
    exact chance_nn hq _
end ConstrainedForest.Instance.TrailSystem
