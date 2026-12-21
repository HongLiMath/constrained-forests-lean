import LayerOpt
/-! Repaint a layer at one common radius. The cost removed from a
minimizer is paid only on edges hit at one endpoint. -/
set_option autoImplicit false
namespace ConstrainedForest.Anchors
open Planar Kruskal
variable {α : Type} {n : Nat} {A : Anchors α n} {F : α → Fin n}
    {s t : Rat} {Q : Patch n} {e : Leg α} {E : List (Leg α)}
namespace Repaint
variable (B : A.Repaint s Q)

theorem compare (hs : 0 < s) (hf : A.Valid F) (he : A.Local s e) (hl : 3*s ≤ t) (hr : t ≤ 4*s) :
    A.cost (B.applyAt F t) e + credit A F Q e ≤ A.cost F e + B.penalty t e := by
  have hv := B.valid hf hs hr
  have hc := credit_le A hf.1 Q e
  cases hb : over (B.hit e.x) (B.hit e.y) t with
  | true =>
    rw [penalty,hb,ind_true,Rat.mul_one,Rat.add_comm (A.cost F e)]
    exact price_add (he.bound hv.1) hc
  | false =>
    rw [penalty,hb,ind_false,Rat.mul_zero,Rat.add_zero]
    by_cases hx : t < B.hit e.x
    · have hy : t < B.hit e.y := by
        apply Classical.byContradiction
        intro hn; simp [over,hx,hn] at hb
      have hm : Q.keep (A.m e.x) ≠ true := by
        intro hq
        have hh := B.early e.x hq
        have := he.2.2.1
        grind
      rw [credit,Bool.eq_false_iff.mpr hm,ind_false,Rat.zero_mul,Rat.add_zero,cost,
        B.misses F hx,B.misses F hy]
      exact Rat.le_refl
    · have hy : ¬t < B.hit e.y := by intro ht; simp [over,hx,ht] at hb
      have h1 := Rat.le_trans (Rat.not_lt.mp hx) hr
      have h2 := Rat.le_trans (Rat.not_lt.mp hy) hr
      have h3 := B.same e he.1 he.2.2.2.2.2 h1 h2
      have hz : A.cost (B.applyAt F t) e = 0 := by
        rw [cost,B.hits F he.2.1 hx,B.hits F he.2.2.2.1 hy,h3,
          A.metric.diag _ (B.near _ he.2.2.2.1 h2).1]
      rw [hz,Rat.zero_add]
      exact hc

theorem rebate (hs : 0 < s) (hf : A.Valid F) (he : ∀ e ∈ E, A.Local s e)
    (hm : ∀ g, A.Valid g → rs E (A.cost F) ≤ rs E (A.cost g))
    (hl : 3*s ≤ t) (hr : t ≤ 4*s) :
    rs E (credit A F Q) ≤ rs E (B.penalty t) := by
  have hh := rs_mono (xs:=E) (fun _ hx => B.compare hs hf (he _ hx) hl hr)
  rw [rs_add,rs_add] at hh
  exact Rat.add_le_add_left.mp (Rat.le_trans
    (Rat.add_le_add_right.mpr (hm _ (B.valid hf hs hr))) hh)

def breaks (E : List (Leg α)) := E.map (fun e => B.hit e.x) ++ E.map (fun e => B.hit e.y)
theorem penalty_mean (hs : 0 < s) (he : e ∈ E) (hg : e ∈ A.G) {ds : Mesh}
    (hm : Part (3*s) (4*s) (B.breaks E) ds) :
    area ds (fun t => B.penalty t e) ≤ 160030*s*e.len := by
  have h0 : 3*s ≤ 4*s := by grind
  have hl : B.hit e.x ∈ B.breaks E := List.mem_append_left _ (List.mem_map.mpr ⟨_,he,rfl⟩)
  have hr : B.hit e.y ∈ B.breaks E := List.mem_append_right _ (List.mem_map.mpr ⟨_,he,rfl⟩)
  unfold penalty
  rw [area_smul,hm.band_measure h0 hl hr]
  apply Rat.mul_le_mul_of_nonneg_left _ (by grind)
  have hh := gap_le.mp (B.lip e hg)
  exact variation_le h0 (by grind) (by grind) (A.length_nn hg)

include B in
theorem layer_credit (hs : 0 < s) (hf : A.Valid F) (he : ∀ e ∈ E, A.Local s e)
    (hm : ∀ g, A.Valid g → rs E (A.cost F) ≤ rs E (A.cost g)) :
    rs E (credit A F Q) ≤ 160030*span E := by
  have hd := mesh_spec (show 3*s ≤ 4*s by grind) (B.breaks E)
  have ht := hd.mono (f:=fun _ => rs E (credit A F Q)) (g:=fun t => rs E (B.penalty t))
    (fun d h => B.rebate hs hf he hm (Rat.le_of_lt (hd.valid d h).2.1)
      (Rat.le_of_lt (hd.valid d h).2.2))
  rw [area_const,hd.length,show 4*s-3*s=s by grind,area_rs] at ht
  have hu := rs_mono (xs:=E) (fun _ h => B.penalty_mean hs h (he _ h).1 hd)
  rw [rs_smul] at hu
  apply Rat.le_of_mul_le_mul_left _ hs
  rw [← Rat.mul_assoc,Rat.mul_comm s 160030]
  exact Rat.le_trans ht hu
end Repaint
end ConstrainedForest.Anchors
