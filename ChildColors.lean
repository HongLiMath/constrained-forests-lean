import RootAccount
/-! Every child of a tied refinement is a union of original strict
subballs. This is the global support condition for the coloring tests. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Planar Off BSet Kruskal Rounding Paint
namespace Strata
variable {n : Nat} {P : Mask n} {L : Book n} {q : Branch n} {u : Table n}

theorem Levelled.closed_child (h : Levelled u q) (hl : q.Legal)
    {A : Mask n} {x y : Fin n} (ha : A ∈ q.kids) (hx : A x = true) (hy : q.top y = true)
    (he : u x y < q.p) : A y = true := by
  obtain ⟨C,hc,hc'⟩ := hl.covers _ hy
  by_cases hd : A=C
  · rw [hd]; exact hc'
  · rw [h.apart _ ha _ hc hd _ _ hx hc'] at he
    exact False.elim (Rat.not_lt.mpr Rat.le_refl he)

theorem child_global (h : History u P L) :
    ∀ q ∈ L, ∀ A ∈ q.kids, ∀ x y, A x = true → P y = true → u x y < q.p → A y = true := by
  induction h with
  | leaf => simp
  | @node q f hl hr hs ih =>
    intro r hm A ha x y hx hy he
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hr.closed_child hl ha hx hy he
    · obtain ⟨C,hc,hc'⟩ := List.mem_flatMap.mp hm
      obtain ⟨hb,hw,_⟩ := (hs C hc).member _ hc'
      have hp := prices_below (hs C hc) hc' (fun a b hu hv =>
        hr.close _ _ (hl.below C hc a hu) (hl.below C hc b hv))
      exact ih C hc r hc' A ha x y hx
        (hr.closed_child hl hc (hb _ (hw.below _ ha _ hx)) hy (lt_le he hp)) he

theorem whole_free (h : History u P L) (hu : UltraOn P u) (hq : q ∈ L)
    {A : Mask n} (ha : A ∈ q.kids) : Free P u q.p A := by
  intro x y hx hy he
  have he' := he
  rw [hu.symm hx hy] at he'
  exact Bool.eq_iff_iff.mpr ⟨fun hx' => child_global h q hq A ha x y hx' hy he,
      fun hy' => child_global h q hq A ha y x hy' hx he'⟩

end Strata

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def bufferAt (p : Rat) := buffer (H.phase d) (bin p)
def buffered (q : Branch I.n) := q.weight * ind (H.bufferAt d q.p)
theorem flag_eq {p : Rat} (hp : 0 < p) :
    H.bufferAt d (H.rounded d p) = H.inBuffer d p := by
  have ht : InBin (H.phase d) (decade (H.microPrice d p)) (H.rounded d p) :=
    ⟨_,H.micro_positive d hp,rfl,rfl⟩
  rw [bufferAt,ht.index,inBuffer]

variable {H d} {L : Book I.n} {q : Branch I.n} {l : Nat} {X : Fin l → I.Cut}
namespace Priced
variable (h : H.Priced d) (hc : H.Coarse d L)
include h hc
theorem whole_colors (hq : q ∈ L) (hf : H.bufferAt d q.p = false)
    (hx : ∀ i, X i ∈ q.kids) : H.Monochrome d X := by
  obtain ⟨hs,hl,hr⟩ := hc.member _ hq
  obtain ⟨a,b,ha,hb,he⟩ := hr.attained hl
  have hp : 0 < H.coarseBott d a b := by rw [he]; exact hr.pos
  have hw := coarse_pos_inv h.nonneg (hs _ ha) (hs _ hb) hp
  refine h.regular_colors (hs _ ha) (hs _ hb) hp ?_ ?_ ?_
  · rw [← H.flag_eq d hw]
    exact (congrArg (H.bufferAt d) he).trans hf
  · intro i x hx'
    have ht := hl.below _ (hx i) _ hx'
    rw [he]; exact ⟨hs x ht,hr.close _ _ ha ht⟩
  · intro i
    rw [he]
    exact whole_free hc (H.coarse_ultra d h.nonneg) hq (hx i)

theorem buffer_units :
    rs L (H.buffered d) ≤
    2 * rs (run H.P d) (fun q => H.rounded d q.p * ind (H.inBuffer d q.p)) := by
  let f := fun p => p * ind (H.bufferAt d p)
  have hf : f 0 = 0 := Rat.zero_mul _
  have he := reprice_sum h.nonneg (H.coarse_order' d) (H.coarse_zero' d) hc f hf
  have hw : rs (run H.P d) (fun q => f (H.rounded d q.p)) =
      rs (run H.P d) (fun q => H.rounded d q.p * ind (H.inBuffer d q.p)) := by
    apply rs_congr
    intro r hr
    unfold f
    by_cases hh : 0 < r.p
    · rw [H.flag_eq d hh]
    · rw [Rat.le_antisymm (Rat.not_lt.mp hh) (fee_nonneg h.nonneg _ hr),H.coarse_zero',
        Rat.zero_mul,Rat.zero_mul]
  rw [← hw,← he,← rs_smul]
  apply rs_mono
  intro q hq
  obtain ⟨_,hl,hr⟩ := hc.member _ hq
  have ht := (hl.weight_bound (Rat.le_of_lt hr.pos)).2
  unfold buffered Branch.tax f
  rw [← Rat.mul_assoc (q.k-1),← Rat.mul_assoc 2]
  exact Rat.mul_le_mul_of_nonneg_right ht (ind_nonneg _)

end Priced
end Instance.TrailSystem
end ConstrainedForest
