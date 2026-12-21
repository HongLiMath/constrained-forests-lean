import Stack
/-! The source potential is well defined at ties of nearest terminals.
A terminal that changes a sublevel class can only do so above the
corresponding annulus. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Rounding

theorem Kruskal.UltraOn.threshold {n : Nat} {P : BSet (Fin n)} {u : Table n}
    (h : UltraOn P u) {a b c : Fin n} (ha : P a = true) (hb : P b = true) (hc : P c = true)
    (p : Rat) : p ≤ u b c ∨ (p ≤ u a b ↔ p ≤ u a c) := by
  by_cases he : p ≤ u b c
  · exact .inl he
  · have hl := h.strong ha hb hc
    have hr := h.strong ha hc hb
    rw [h.symm hc hb] at hr
    right
    constructor
    · intro hn; exact hr.elim (Rat.le_trans hn) (fun hh => False.elim (he (Rat.le_trans hn hh)))
    · intro hn; exact hl.elim (Rat.le_trans hn) (fun hh => False.elim (he (Rat.le_trans hn hh)))

theorem twice_small_round {r a p : Rat} (hr : 0 < r) (ha : a ≤ halfPow 1)
    (hp : p ≤ (1+2*a)*r) : p ≤ 2*r := by
  apply Rat.le_trans hp
  exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans
    (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left ha (by decide +kernel)))
    (by decide +kernel)) (Rat.le_of_lt hr)

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def nearFor (a : I.Vertex) (x : Pin I) :=
  (argmin (x.dist d) ((List.finRange I.n).filter H.P)).getD a
def coneVia (a b : I.Vertex) (x : Pin I) :=
  tollValue (H.prices d) (x.dist d a) (H.coarseBott d a b) (H.radius d x)
def cone (a : I.Vertex) (x : Pin I) := H.coneVia d a (H.nearFor d a x) x
def weightedDist : Table I.n := fun a b => d a b + premium (H.prices d) (H.coarseBott d a b)
theorem rounded_twice {p : Rat} (hp : 0 ≤ p) : H.rounded d p ≤ 2*p := by
  by_cases he : 0 < p
  · have hk := (H.exponent_range d p).1
    have h1 : 1 ≤ L₂/2 := by decide +kernel
    exact twice_small_round he (hp_anti (Nat.le_trans h1 hk)) (H.rounded_bound d he).2
  · rw [Rat.le_antisymm (Rat.not_lt.mp he) hp,H.coarse_zero',Rat.mul_zero]; exact Rat.le_refl

variable {H d} {a b c : I.Vertex} {x : Pin I}
theorem nearFor_spec (ha : H.P a = true) (d : Table I.n) (x : Pin I) :
    H.P (H.nearFor d a x) = true ∧ H.radius d x = x.dist d (H.nearFor d a x) := by
  obtain ⟨b,hb⟩ := argmin_exists (w:=x.dist d) (xs:=(List.finRange I.n).filter H.P)
    ⟨a,List.mem_filter.mpr ⟨mem_all _,ha⟩⟩
  rw [nearFor,radius,depth,hb]
  exact ⟨(List.mem_filter.mp (argmin_spec hb).1).2,rfl⟩

namespace Priced
variable (h : H.Priced d)
include h
theorem coarse_bounded (hb : H.P b = true) (hc : H.P c = true) :
    H.coarseBott d b c ≤ 2*d b c :=
  Rat.le_trans (H.rounded_twice d (bott_nonneg h.nonneg hb hc))
    (Rat.mul_le_mul_of_nonneg_left (bott_le h.nonneg hb hc) (by decide +kernel))
theorem cone_eq (ha : H.P a = true) (hb : H.P b = true)
    (hx : Profile H.P d (x.dist d)) (he : H.radius d x = x.dist d b) :
    H.cone d a x = H.coneVia d a b x := by
  obtain ⟨hc,hc'⟩ := nearFor_spec ha d x
  have hd := Rat.le_trans (h.coarse_bounded hc hb)
    (Rat.mul_le_mul_of_nonneg_left (hx.path hc hb) (by decide +kernel))
  rw [← he,← hc'] at hd
  have hn := depth_pos hx ⟨a,ha⟩
  have hl : H.coarseBott d (H.nearFor d a x) b ≤ 8*H.radius d x :=
    (show ∀ r z : Rat, r ≤ 2*(z+z) → 0 ≤ z → r ≤ 8*z by intros; grind) _ _ hd hn
  unfold cone coneVia tollValue stack
  apply congrArg (_+·)
  apply rs_congr
  intro p hp
  apply ramp_swap ((grid_prices H d).price p hp).pos
  exact ((H.coarse_ultra d h.nonneg).threshold ha hc hb p).imp_left (fun ht => Rat.le_trans ht hl)
end Priced
end Instance.TrailSystem
end ConstrainedForest
