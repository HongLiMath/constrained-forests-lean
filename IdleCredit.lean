import IdleSlots
/-! All nonbinary descendants of a surviving refinement fit their parent's credit. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace SecondPass
variable (z : H.SecondPass d M L a N s W C F)
include z

theorem kept_credit (hq : q ∈ L) (hk : H.secondKeep d M L a N q=true) :
    waitingSum (H.secondFinal d M L a N q) (H.isOrdinary d M L a N) ≤
      5*parentCredit L a q := by
  have hf := z.final_pass.atNode _ hq
  obtain ⟨r,R,he,ht,hp⟩ := hf.top (z.start.history.member _ hq).2.1
  have hr : r ∈ H.secondFinal d M L a N q := by rw [he];exact List.mem_cons_self
  rw [waitingSum,rs_single hf.unique hr]
  · have hh := z.kept_node hq hk hr
    rw [waiting,z.ordinary_flag hq hr,hk,Bool.true_and]
    split
    · exact Rat.mul_nonneg (by decide +kernel) (parentCredit_nn z.start.history a q)
    next hn =>
      have hm := hh.2.1.legal.many
      simp only [decide_eq_true_iff] at hn
      obtain ⟨_,hl,v,hv,ha,hu⟩ := hh.2.2 (by omega)
      rw [Branch.weight,hp]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hl)
        (Rat.le_of_lt (z.start.history.member _ hq).2.2.pos))
        (Rat.mul_le_mul_of_nonneg_left (parentCredit_ge z.start.history hq hv ha hu)
          (by decide +kernel))
  · intro u hu hn
    have hh := z.kept_node hq hk hu
    have hm := hh.2.1.legal.many
    have hl : ¬3 ≤ u.kids.length := fun hx =>
      hn (hf.top_inj hr hu ((hh.2.2 hx).1.trans ht.symm))
    simp [waiting,z.ordinary_flag hq hu,hk,show u.kids.length=2 by omega]

theorem final_credit (hq : q ∈ L) :
    waitingSum (H.secondFinal d M L a N q) (H.isOrdinary d M L a N) ≤
      waiting q a + (if H.secondPicked d M L a N q then q.weight else 0) +
      5*parentCredit L a q := by
  have hw := Branch_weight_nn z.start.history hq
  have hn := Rat.mul_nonneg (show (0:Rat) ≤ 5 by decide +kernel)
    (parentCredit_nn z.start.history a q)
  cases hk : H.secondKeep d M L a N q with
  | true =>
    have hh := z.kept_credit hq hk
    simp only [secondKeep,Bool.and_eq_true,Bool.not_eq_true'] at hk
    simpa [waiting,hk.1,hk.2] using hh
  | false =>
    have hm : H.secondFinal d M L a N q=[q] := by simp [secondFinal,hk]
    have ho := z.ordinary_flag hq (r:=q) (by simp [hm])
    rw [hm]
    simp only [hk,Bool.false_and] at ho
    have hx : ∀ b c : Bool, ∀ w z : Rat, (b && !c)=false → 0 ≤ w → 0 ≤ z →
        w ≤ (if b then 0 else w)+(if c then w else 0)+z := by
      intro b c w z
      cases b <;> cases c <;> simp <;> grind
    simp only [waitingSum,rs_cons,rs_nil,Rat.add_zero,waiting,ho,Bool.false_eq_true,↓reduceIte]
    exact hx _ _ _ _ hk hw hn

end SecondPass
end ConstrainedForest.Instance.TrailSystem
