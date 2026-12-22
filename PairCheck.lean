import SharedCapacity
/-! The two-child inequality, with the full mutual capacity of the
terminal graph, and its zero-union consequence. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n}
    {M : Engine I} {s : I.Site} {X : Fin 2 → I.Cut} {U V : I.Cut} {a : Rat}
def duo (U V : I.Cut) (i : Fin 2) := if i=0 then U else V
@[simp] theorem duo_left (U V : I.Cut) : duo U V 0 = U := rfl
@[simp] theorem duo_right (U V : I.Cut) : duo U V 1 = V := rfl

theorem duo_apart (h : disj U V) : apart (duo U V) := by
  intro i j v hi hj
  have hi' : i=0 ∨ i=1 := by omega
  have hj' : j=0 ∨ j=1 := by omega
  rcases hi' with rfl|rfl <;> rcases hj' with rfl|rfl
  · rfl
  · exact False.elim (Bool.noConfusion ((h v hi).symm.trans hj))
  · exact False.elim (Bool.noConfusion ((h v hj).symm.trans hi))
  · rfl
theorem duo_mark (hd : disj U V) (hu : U ∈ H.smallCuts M) (hv : V ∈ H.smallCuts M) :
    H.Marking d M (duo U V) := by
  refine ⟨duo_apart hd,?_⟩
  intro i
  have : i=0 ∨ i=1 := by omega
  rcases this with rfl|rfl
  · exact hu
  · exact hv

theorem Arena.pair_bound (h : H.Arena d M s) (hx : H.Marking d M X)
    (hm : H.Monochrome d X) (ht : I.Tested s.y (H.pairCheck d M X))
    (h0 : I.f (X 0) = true) (h1 : I.f (X 1) = true) (h2 : I.f (cup (X 0) (X 1)) = true)
    (hl : H.bar d M (X 0) ≤ 2+a) (hr : H.bar d M (X 1) ≤ 2+a) :
    4 ≤ 4+22*a-H.shared d M (X 0) (X 1)+H.overhead s := by
  have ha := hm.pure h.ready
  have hh := h.partition hx rfl (ha.fits (plain _).toTest) ht h0 h1 h2
  rw [hx.three_total,ha.only_outer] at hh
  have he := h.first (A:=H.uniformPlan d M X) hx rfl
  rw [surplus_two] at he
  exact (show ∀ x y a b v r : Rat, 4 ≤ x+y-v+10*b+r → b ≤ x-2+(y-2) →
      x ≤ 2+a → y ≤ 2+a → 4 ≤ 4+22*a-v+r by intros; grind) _ _ _ _ _ _ hh he hl hr

theorem pair_contra {a r v : Rat} (h : 22*a+r < v) (h' : 4 ≤ 4+22*a-v+r) : False := by
  grind

theorem Arena.pair_zero (h : H.Arena d M s)
    (hd : disj U V) (hu : U ∈ H.smallCuts M) (hv : V ∈ H.smallCuts M)
    (hm : H.Monochrome d (duo U V)) (ht : I.Tested s.y (H.pairCheck d M (duo U V)))
    (h0 : I.f U = true) (h1 : I.f V = true)
    (hl : H.bar d M U ≤ 2+a) (hr : H.bar d M V ≤ 2+a)
    (he : 22*a+H.overhead s < H.shared d M U V) : I.f (cup U V) = false := by
  apply Bool.eq_false_iff.mpr
  intro ht'
  have hh := h.pair_bound (a:=a) (X:=duo U V) (duo_mark hd hu hv) hm ht
  simp only [duo_left,duo_right] at hh
  exact pair_contra he (hh h0 h1 ht' hl hr)
end ConstrainedForest.Instance.TrailSystem
