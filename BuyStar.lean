import Star
import PositivePairs
/-! Feasibility, accounting and strict progress for one purchase. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet Kruskal
theorem price_add {u v x y : Rat} (h : u ≤ x) (k : v ≤ y) : u+v ≤ x+y :=
  Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr k)
theorem strict_saving {p t r : Rat} (h : 0 ≤ p) (h' : p < t*r) (ht : 0 < t) :
    0 < r := by
  apply Rat.not_le.mp
  intro hr
  have := Rat.mul_le_mul_of_nonneg_left hr (Rat.le_of_lt ht)
  grind

namespace Instance
variable {I : Instance}
namespace Star
variable (t : I.Star) (q : I.Shopping)
theorem no_increase (x y : I.Vertex) : (t.buy q).C.d x y ≤ q.C.d x y := by
  simp only [buy,Chart.identify_d]
  exact Rat.le_trans (reduced _ _ _ _ _) (reduced _ _ _ _ _)
end Star

namespace Space
variable {S : I.Space} {q : I.Shopping} {t : I.Star}
namespace Sound
variable (h : S.Sound q.C q.F) (ht : t.legal S)
include h ht

theorem buy_spec :
    sub (t.bought q.C) S.M ∧ I.cost (t.bought q.C) ≤ t.starPrice q.C ∧
      S.Sound (t.buy q).C (t.buy q).F := by
  obtain ⟨hx,ha,hb,hc⟩ := ht
  have ha' := h.included _ ha
  have hb' := h.included _ hb
  have hc' := h.included _ hc
  refine ⟨sub_cup (sub_cup (h.support hx ha') (h.support hx hb')) (h.support hx hc'),?_,?_⟩
  · exact Rat.le_trans (I.cost_union _ _) (price_add
      (Rat.le_trans (I.cost_union _ _) (price_add (h.length hx ha') (h.length hx hb'))) (h.length hx hc'))
  · have hf : sub q.F (t.buy q).F := inl_sub _ _
    have h1 : I.Links (t.buy q).F t.x t.a :=
      I.links_sub (sub_cup hf (sub_trans (inl_sub _ _)
        (sub_trans (inl_sub _ _) (inr_sub _ _)))) (h.path hx ha')
    have h2 : I.Links (t.buy q).F t.x t.b :=
      I.links_sub (sub_cup hf (sub_trans (inr_sub _ _)
        (sub_trans (inl_sub _ _) (inr_sub _ _)))) (h.path hx hb')
    have h3 : I.Links (t.buy q).F t.x t.c :=
      I.links_sub (sub_cup hf (sub_trans (inr_sub _ _) (inr_sub _ _))) (h.path hx hc')
    have h4 := (h.weaken hf).identify ha' hb' (I.links_trans (I.links_symm h1) h2)
    exact h4.identify ha' hc' (I.links_trans (I.links_symm h1) h3)

theorem star_drop :
    mst S.P q.C.d = mst S.P (t.buy q).C.d + t.value (bott S.P q.C.d) := by
  simp only [Star.buy,Chart.identify_d]
  exact h.ready.triple ht.2.1 ht.2.2.1 ht.2.2.2

theorem price_nonneg : 0 ≤ t.starPrice q.C := by
  obtain ⟨hx,ha,hb,hc⟩ := ht
  have := h.nonneg _ _ hx (h.included _ ha)
  have := h.nonneg _ _ hx (h.included _ hb)
  have := h.nonneg _ _ hx (h.included _ hc)
  unfold Star.starPrice
  grind

theorem buy_progress (hp : t.starPrice q.C < (1-gammaCF)*t.value (bott S.P q.C.d)) :
    positivePairs (t.buy q).C.d < positivePairs q.C.d := by
  have h1 := strict_saving (h.price_nonneg ht) hp discount_pos
  obtain ⟨_,ha,hb,hc⟩ := ht
  have he : 0 < q.C.d t.a t.b ∨ 0 < q.C.d t.a t.c := by
    have h2 := bott_le h.term_nn ha hb
    have h3 := bott_le h.term_nn ha hc
    have h4 := least_left (bott S.P q.C.d t.a t.c) (bott S.P q.C.d t.b t.c)
    unfold Star.value at h1
    grind
  rcases he with he | he
  · apply pairs_lt (t.no_increase q) he
    simp only [Star.buy,Chart.identify_d]
    apply Rat.le_trans (reduced _ _ _ _ _)
    rw [zeroed _ _ _ h.term_nn ha hb (h.ready.diag _ ha) (h.ready.diag _ hb)]
    exact Rat.le_refl
  · apply pairs_lt (t.no_increase q) he
    simp only [Star.buy,Chart.identify_d]
    have hk := h.ready.after ha hb
    rw [zeroed _ _ _ hk.nn ha hc (hk.diag _ ha) (hk.diag _ hc)]
    exact Rat.le_refl

end Sound
end Space
end Instance
end ConstrainedForest
