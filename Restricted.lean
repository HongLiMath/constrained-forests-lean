import Plateau
/-! Universal dual metric certificates for the restricted table.
Taking any dual vector of cuts constant on the short pairs gives
a metric vanishing on those pairs. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal
variable {α : Type}
theorem Lips.join {F : α → Rat} {xs ys : List (Leg α)} (h : Lips xs F) (k : Lips ys F) :
    Lips (xs ++ ys) F := fun s hs => (List.mem_append.mp hs).elim (h s) (k s)

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d u : Table I.n) (j : Key I)
def flattened (a : I.Vertex) (x : Pin I) :=
  plateau (H.sites d j) u (H.ownerPrice d j) a (x.dist d)

namespace Placed
variable {H d u j} {a b : I.Vertex} {s : LineSeg I} {x : Pin I} {y : I.Point}
    (h : H.Placed d y) (hj : j ∈ H.groups d)
    (hu : ShortQuotient (H.sites d j) d u (H.ownerPrice d j)) (ha : H.sites d j a = true)
include h hj hu ha
theorem flattened_site (hb : H.sites d j b = true) :
    H.flattened d u j a (.site b) = u a b := by
  have h0 : 0 ≤ 2*H.ownerPrice d j :=
    Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (h.owner_bound hj).1)
  have hk := h.contained _ (h.sites_sub j _ hb)
  exact plateau_flat hu (h.sites_sub j) ha hb (h.profile hk) (by rw [Pin.dist,h.diag _ hk]; exact h0)

theorem flattened_walk (hs : s ∈ H.belonging d j) :
    H.flattened d u j a s.x = H.flattened d u j a s.y := by
  obtain ⟨b,hb,hl,hr⟩ := h.green_ball hj hs
  have ht := h.belonging_fair hs
  exact (plateau_flat hu (h.sites_sub j) ha hb ht.left hl).trans
    (plateau_flat hu (h.sites_sub j) ha hb ht.right hr).symm

theorem cheap_lips : Lips (H.cheapNetwork d j) (H.flattened d u j a) := by
  apply Lips.join
  · apply Lips.inflated
    intro s hs
    rw [h.flattened_walk hj hu ha hs,gap_diag,Rat.zero_mul]
    exact Rat.le_refl
  · apply Lips.inflated
    intro s hs
    have he := h.other_fair hj hs
    exact plateau_gap ha _ _ he.nn (he.step.restrict (h.sites_sub j))

omit ha in
theorem cheap_domination : Dominates (H.sites d j) u Pin.site (H.cheapNetwork d j) :=
  fun a ha => ⟨H.flattened d u j a,fun _ hb => h.flattened_site hj hu ha hb,h.cheap_lips hj hu ha⟩
end Placed
end Instance.TrailSystem
end ConstrainedForest
#print axioms ConstrainedForest.Instance.TrailSystem.Placed.cheap_domination
