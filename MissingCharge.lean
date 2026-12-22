import RootFee
/-! A skipped small regular branch either owns the root price or spends the participation tolerance. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (N : Decomposer (Link I)) (q : Branch I.n)

variable {H d M N q} {L : Book I.n} {A B : I.Cut} {r : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat}

theorem missing_point {a z k p x c r : Rat}
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hz' : z ≤ 1) (hp : 0 ≤ p) (hk : k ≤ a)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hx : r=p ∨ p*z ≤ c) (he : x=k*p) :
    z*x ≤ a*(r+c) := by
  have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right hk hp) hz
  have h2 : p*z ≤ r+c := by
    have h3 := Rat.mul_le_mul_of_nonneg_left hz' hp
    grind
  have h4 := Rat.mul_le_mul_of_nonneg_left h2 ha
  rw [he]
  rw [Rat.mul_comm z (a*p),Rat.mul_assoc] at h1
  exact Rat.le_trans h1 h4

theorem Placed.missing_pointwise (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d) :
    firstSlack * H.firstMissing d M q ≤
      (arityLimit:Rat)*(H.rootPrice q+Strata.cost (H.market d M) q) := by
  have hr : 0 ≤ H.rootPrice q := by
    rw [rootPrice]; split
    · exact Rat.le_of_lt (h.coarse.member _ hq).2.2.pos
    · exact Rat.le_refl
  have hc := h.node_cost_nn hm h.coarse hq
  have ha := Rat.natCast_nonneg (a:=arityLimit)
  have hp := Rat.le_of_lt (h.coarse.member _ hq).2.2.pos
  rw [firstMissing]
  split
  next hh =>
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hh
    obtain ⟨⟨hb,hl⟩,he⟩ := hh
    have hk : q.kids.length ≤ arityLimit := by simp [large,hb] at hl; omega
    refine missing_point ha (Rat.le_of_lt firstSlack_pos) ?_ hp
      (Rat.natCast_le_natCast.mpr hk) hc hr ?_ rfl
    · exact Rat.le_trans (fp_anti (show 0 ≤ 100 by decide)) (by rw [fp_zero];exact Rat.le_refl)
    · by_cases hx : q.top=H.P
      · exact .inl (if_pos hx)
      · right
        apply Rat.mul_le_mul_of_nonneg_left _ hp
        apply Rat.le_of_lt
        apply Rat.not_le.mp
        intro hz
        exact Bool.noConfusion (he.symm.trans ((h.first_iff hq).mpr ⟨hb,hl,hx,hz⟩))
  next =>
    rw [Rat.mul_zero]
    exact Rat.mul_nonneg ha (Rat.add_nonneg hr hc)
end ConstrainedForest.Instance.TrailSystem
