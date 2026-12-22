import HitProbability
/-! A fixed pair outside the occupied set survives the parent draw by the union bound. -/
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

theorem parent_nn (hq : (m q).Valid) (hv : (m v).Valid) (xs : List (Link I)) :
    0 ≤ withParent q m v xs := hv.lower fun _ _ => chance_nn hq _

theorem absent_attached (ha : A ∈ q.kids) (hh : A ∉ occupiedKids q xs) :
    attached xs q A=false :=
  Bool.eq_false_iff.mpr fun he => hh (List.mem_filter.mpr ⟨ha,he⟩)

theorem attach_join (ha : attached xs q A=false) (hb : attached es q A=false) :
    attached (xs++es) q A=false := by
  unfold attached at *
  rw [List.any_append,ha,hb];rfl

theorem union_pay {f g : Bool} {c p : Rat} (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hs : f=false → g=false → p ≤ c) : p*(1-(ind f+ind g)) ≤ c := by
  cases f <;> cases g <;> simp only [ind_false,ind_true] at * <;> grind

theorem pay_expected {α : Type} {μ : Law α} (hv : μ.Valid)
    (f g : α → Bool) (c : α → Rat) {p t : Rat} (hp : 0 ≤ p)
    (hf : μ.event f+μ.event g ≤ 1-t)
    (hh : ∀ y, p*(1-(ind (f y)+ind (g y))) ≤ c y) : p*t ≤ μ.mean c := by
  have ht := hv.mono (f:=fun y => p*(1-(ind (f y)+ind (g y)))) (g:=c) (fun i _ => hh i.val)
  rw [mean_smul,mean_sub,hv.constant,mean_add] at ht
  have hi : t ≤ 1-(μ.event f+μ.event g) := by grind
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hi hp) ht

theorem pair_after_parent (hq : (m q).Valid) (hv : (m v).Valid) (hp : 0 ≤ p)
    (hs : Promised q m p G) (hg : Adj G A B)
    (ha : attached xs q A=false) (hb : attached xs q B=false)
    (hf : hitProb q (m v) A+hitProb q (m v) B ≤ 1-t) :
    p*t ≤ withParent q m v xs := by
  apply pay_expected hv (fun y => attached y.full q A) (fun y => attached y.full q B)
    (fun y => chance q m (xs++y.full)) hp hf
  intro y
  exact union_pay hp (chance_nn hq _) fun hx hy =>
    hs A B hg (xs++y.full) (attach_join ha hx) (attach_join hb hy)
end ConstrainedForest.Instance.TrailSystem
