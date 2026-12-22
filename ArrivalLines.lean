import SingleArrival
/-! Two pointwise lower bounds that are linear in the remaining arrival count. -/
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

theorem arrival_cases (xs : List (Link I)) (A : I.Cut) :
    arrivals xs A=0 ∨ arrivals xs A=1 ∨ 2 ≤ arrivals xs A := by
  unfold arrivals
  rw [rs_ind]
  generalize (List.filter _ xs).length=n
  by_cases h : n=0
  · left;subst n;rfl
  by_cases h' : n=1
  · right;left;subst n;rfl
  right;right;exact_mod_cast (show 2 ≤ n by omega)

theorem binary_line {c t p u : Rat} {f : Bool} (hp : 0 ≤ p) (ht : 0 ≤ t) (hh : 2*t ≤ 1)
    (hc : 0 ≤ c) (hn : u=0 ∨ u=1 ∨ 2 ≤ u) (hz : u=0 → p ≤ c)
    (ho : u=1 → f=false → p*t ≤ c) : p*t*(2-u-ind f) ≤ c := by
  have h1 := ind_nonneg f
  have h2 := Rat.mul_nonneg hp ht
  rcases hn with h|h|h
  · have hh' := Rat.mul_le_mul_of_nonneg_left hh hp
    have hu := Rat.mul_nonneg h2 h1
    subst u
    grind
  · subst u
    cases f <;> simp only [ind_false,ind_true] at * <;> grind
  · have hu := Rat.mul_le_mul_of_nonneg_left (show 2-u-ind f ≤ 0 by grind) h2
    grind

theorem leaf_line {c p u : Rat} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hn : u=0 ∨ u=1 ∨ 2 ≤ u) (hz : u=0 → p*p ≤ c) : p*p*(1-u) ≤ c := by
  rcases hn with h|h
  · subst u;grind
  · have hu := Rat.mul_le_mul_of_nonneg_left (show 1-u ≤ 0 by grind) (Rat.mul_nonneg hp hp)
    grind
end ConstrainedForest.Instance.TrailSystem
