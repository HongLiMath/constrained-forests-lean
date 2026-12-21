import PairGroups
/-! Separation of a selected endpoint from both ends of another group. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal
theorem inverse_ratio {r p a : Rat} (hp : 0 < p) (ha : 0 ≤ a) (h : p ≤ (1+5*a)*r) :
    p-5*a*p ≤ r := by
  have := Rat.mul_nonneg ha (Rat.le_of_lt hp)
  by_cases he : r ≤ p
  · have := Rat.mul_le_mul_of_nonneg_left he ha
    grind
  · grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def fineBott : Table I.n := fun a b => H.fineLabel d (bott H.P d a b)
def coarseBott : Table I.n := fun a b => H.rounded d (bott H.P d a b)
def sameGroup (a b x y : I.Vertex) := Same (H.fineBott d) a b x y
instance (a b x y : I.Vertex) : Decidable (H.sameGroup d a b x y) := by
  unfold sameGroup; infer_instance

theorem fine_ultra (hn : Nonneg H.P d) : UltraOn H.P (H.fineBott d) :=
  (ultrametric hn).map (H.fine_order' d) (H.fine_zero' d)
theorem coarse_ultra (hn : Nonneg H.P d) : UltraOn H.P (H.coarseBott d) :=
  (ultrametric hn).map (H.coarse_order' d) (H.coarse_zero' d)
theorem unround {p r : Rat} (hp : 0 < p) (hr : 0 ≤ r)
    (he : H.fineLabel d p ≤ H.fineLabel d r) :
    p - 5*H.alpha d p*p ≤ r := inverse_ratio hp
  (Rat.le_trans (Rat.le_of_lt gamma_pos) (H.alpha_range d p).1) (H.fine_weaker d hp hr he)

theorem child_nested {a b x y : I.Vertex} (hn : Nonneg H.P d)
    (ha : H.P a = true) (hb : H.P b = true) (hx : H.P x = true) (hy : H.P y = true)
    (he : H.coarseBott d x y < H.coarseBott d a b) :
    H.fineBott d x y < H.fineBott d a b :=
  H.rounded_strict d (bott_nonneg hn hx hy) (bott_nonneg hn ha hb) he

theorem regular_child {a b x y : I.Vertex} (hn : Nonneg H.P d)
    (ha : H.P a = true) (hb : H.P b = true) (hx : H.P x = true) (hy : H.P y = true)
    (hp : 0 < bott H.P d a b) (hr : H.inBuffer d (bott H.P d a b) = false)
    (he : H.fineBott d x y < H.fineBott d a b) :
    H.coarseBott d x y < H.coarseBott d a b := by
  have hq := bott_nonneg hn hx hy
  have hp' := bott_nonneg hn ha hb
  have hlt : bott H.P d x y < bott H.P d a b :=
    Rat.not_le.mp (fun h => Rat.not_lt.mpr (H.fine_order' d _ _ hp' h) he)
  have he' := H.coarse_order' d _ _ hq (Rat.le_of_lt hlt)
  apply Rat.not_le.mp
  intro hs
  have hh := Rat.le_antisymm hs he'
  by_cases hz : 0 < bott H.P d x y
  · exact Rat.not_lt.mpr (by
      unfold fineBott; rw [H.regular_fine d hp hz hr hh]; exact Rat.le_refl) he
  · have h0 := Rat.le_antisymm (Rat.not_lt.mp hz) hq
    change H.rounded d _ = H.rounded d _ at hh
    rw [h0,H.coarse_zero'] at hh
    have h1 := lt_le hp (H.rounded_bound d hp).1
    rw [hh] at h1
    exact Rat.not_lt.mpr Rat.le_refl h1

theorem far_tie {a b x y : I.Vertex} (hn : Nonneg H.P d)
    (ha : H.P a = true) (hb : H.P b = true) (hx : H.P x = true) (hy : H.P y = true)
    (hp : 0 < bott H.P d a b) (he : bott H.P d a b = bott H.P d x y)
    (hd : ¬H.sameGroup d a b x y) :
    let p := bott H.P d a b
    Apart (bott H.P d) (p-5*H.alpha d p*p) a b x y := by
  have ht : H.fineBott d a b = H.fineBott d x y := congrArg (H.fineLabel d) he
  have hu := (H.fine_ultra d hn).apart_tie ha hb hx hy ht hd
  rcases hu with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact .inl ⟨H.unround d hp (bott_nonneg hn ha hx) h1,H.unround d hp (bott_nonneg hn ha hy) h2⟩
  · exact .inr ⟨H.unround d hp (bott_nonneg hn hb hx) h1,H.unround d hp (bott_nonneg hn hb hy) h2⟩
end Instance.TrailSystem
end ConstrainedForest
