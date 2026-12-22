import MarkCharges
/-! A combined upper bound for both choices of direction and the entire nongreen budget. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : ConvexRecovery N)
include g h hi

theorem mark_total (hw : H.massCost=W) (hb : H.Dstar d ≤ gammaCF^90*H.massCost) :
    rs (H.sourceBook L a) (H.markFee d M L a) ≤ uPower 90*W := by
  rw [show H.markFee d M L a = (fun q => H.sourceGray d M q +
    (H.sourceDir d L a q true+H.sourceDir d L a q false)) from rfl,rs_add,rs_add,
    g.dir_sources h,g.dir_sources h]
  have he := h.placed.gray_total h.ready hb
  have hl := h.placed.dir_small (fun _ => true) hb
  have hr := h.placed.dir_small (fun _ => false) hb
  rw [hw,Rat.mul_assoc,Rat.mul_assoc (1000000:Rat)] at he
  rw [hw,Rat.mul_assoc] at hl hr
  have hz := Rat.le_of_lt hi.positive
  have hu : wasteFactor*W ≤ uPower 91*W :=
    Rat.mul_le_mul_of_nonneg_right (hp_anti (by decide +kernel : 2200*91 ≤ 70*L₂)) hz
  have hv : outerFactor*W ≤ uPower 91*W :=
    Rat.mul_le_mul_of_nonneg_right (hp_anti (by decide +kernel : 2200*91 ≤ B₀)) hz
  have hx : lambdaC*W ≤ uPower 91*W :=
    Rat.mul_le_mul_of_nonneg_right (hp_anti (by decide +kernel : 2200*91 ≤ L₂/2)) hz
  exact (show ∀ a b c z u v l m n : Rat, a ≤ b → b ≤ 2*u+1000000*v →
    c ≤ 100*l → z ≤ 100*l → u ≤ m → v ≤ m → l ≤ m → 0 ≤ m → 1000000000*m ≤ n →
    a+(c+z) ≤ n by intros;grind) _ _ _ _ _ _ _ _ _ (g.gray_sources h) he hl hr hu hv hx
    (Rat.mul_nonneg (up_nn _) hz) (separated_scales (by decide) hz)

theorem marked_total (hw : H.massCost=W) (hb : H.Dstar d ≤ gammaCF^90*H.massCost) :
    rs (H.lossMarkList d M L a) Branch.p ≤ uPower 60*W := by
  have hd : (H.lossMarkList d M L a).Nodup := (g.plan.regional_layout.unique.filter _).filter _
  have hs : InSet (H.sourceBook L a) (H.lossMarkList d M L a) :=
    fun _ hr => (Sampled.ordinary_iff.mp (List.mem_filter.mp hr).1).1
  apply Rat.le_of_mul_le_mul_left _ (up_pos 30)
  rw [←Rat.mul_assoc,←up_add,←rs_smul]
  apply Rat.le_trans _ (g.mark_total h hi hw hb)
  apply Rat.le_trans _ (rs_included hd hs (f:=H.markFee d M L a)
    (fun _ _ => mark_positive h _ _ _))
  exact rs_mono fun _ hr => Rat.le_of_lt (of_decide_eq_true (List.mem_filter.mp hr).2)
#print axioms marked_total

end Prepared
end ConstrainedForest.Instance.TrailSystem
