import PTOverdraft
import PTActiveSlope
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! If usage is binding, the multiplier is an affine expression in the current point divided by the sum of squares of active prices. Only the increment in height, not the incoming height, is multiplied by a constant. -/
set_option maxHeartbeats 1100000
variable {I : Instance} {d k l : Nat}
def VectorGrid (I : Instance) (k : Nat) (v : I.Point) :=
  ∃ a, Scale a k ∧ ∀ e, OnGrid a k (v e)

theorem VectorGrid.mono {v : I.Point} (h : VectorGrid I k v) (hl : k ≤ l) :
    VectorGrid I l v := by
  obtain ⟨a,ha,hv⟩ := h
  exact ⟨a,ha.mono hl,fun e => (hv e).mono hl⟩

theorem OnGrid.box {x : Rat} (h : OnGrid d k x) (hd : Scale d k) :
    OnGrid d k (ConstrainedForest.box x) := by
  unfold ConstrainedForest.box
  split
  · exact .zero ..
  split
  · exact .one hd
  exact h

namespace BudgetProjection
variable {z : I.Point} {t : Rat} {a p u c : Nat}
def inverseHeight (I : Instance) (p : Nat) := p+p+I.m+(p+p+I.m)+4
def extra (I : Instance) (p c : Nat) := p+I.m+c+1+inverseHeight I p

theorem inverse (ha : Scale a p) (hp : ∀ e, OnGrid a p (I.price e)) (z : I.Point) (t : Rat) :
    rsize (slope I z t)⁻¹ ≤ inverseHeight I p := by
  have hg : OnGrid (a*a) (p+p+I.m) (slope I z t) :=
    OnGrid.range (fun e => (hp e).mul (rateGrid hp e))
  exact Nat.le_trans (reciprocal_size _) (hg.bits ((ha.mul ha).mono (Nat.le_add_right ..)))

theorem solve (hd : Scale d k) (hz : ∀ e, OnGrid d k (z e))
    (ha : Scale a p) (hp : ∀ e, OnGrid a p (I.price e))
    (hu : Scale u c) (hb : OnGrid u c (I.usage z t)) (hs : slope I z t ≠ 0) :
    ∃ q, Scale q (extra I p c) ∧ OnGrid (d*q) (k+extra I p c) t := by
  have hw : OnGrid (d*a) (k+p+I.m) (I.weight (base I z t)) := by
    apply OnGrid.range
    intro e
    rw [Rat.mul_comm]
    exact (baseGrid hd hz e).mul (hp e)
  have hv := (hd.mul ha).mono (Nat.le_add_right _ I.m)
  have hx := (hw.enlarge hu).sub (hb.extend hv)
  have hi := inverse ha hp z t
  have hr := hx.mul ((OnGrid.self (slope I z t)⁻¹).mono hi)
  have he : (I.weight (base I z t)-I.usage z t)*(slope I z t)⁻¹ = t := by
    rw [show I.weight (base I z t)-I.usage z t=t*slope I z t by
      rw [affineUsage]; grind,← Rat.div_def,Rat.mul_div_cancel hs]
  rw [he] at hr
  refine ⟨a*u*(slope I z t)⁻¹.den,?_,?_⟩
  · exact ((ha.mul hu).mul ((Scale.den _).mono hi)).mono (by unfold extra; omega)
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact hr.mono (by unfold extra; omega)

theorem shift (hd : Scale d k) (hz : ∀ e, OnGrid d k (z e))
    (ha : Scale a p) (hp : ∀ e, OnGrid a p (I.price e))
    (ht : ∃ q, Scale q l ∧ OnGrid (d*q) (k+l) t) :
    VectorGrid I (k+l+p+1) (I.shifted z t) := by
  obtain ⟨q,hq,h⟩ := ht
  have hs := ((hd.mul hq).mul ha).mono (Nat.le_succ _)
  exact ⟨_,hs,fun e => (((((hz e).enlarge hq).enlarge ha).sub (h.mul (hp e)))).box hs⟩

def projectHeight (I : Instance) (p c : Nat) := extra I p c+p+1

theorem project (b : Rat) (hz : VectorGrid I k z) (hp : VectorGrid I p I.price) :
    VectorGrid I (k+projectHeight I p (rsize b)) (I.project b z) := by
  obtain ⟨d,hd,h⟩ := hz
  obtain ⟨a,ha,hp⟩ := hp
  let t := I.multiplier b z
  change VectorGrid _ _ (I.shifted z t)
  by_cases hs : slope I z t = 0
  · rw [constant hs]
    exact (show VectorGrid I k (base I z t) from ⟨d,hd,baseGrid hd h⟩).mono (Nat.le_add_right ..)
  apply (shift hd h ha hp (l:=extra I p (rsize b)) ?_).mono (by unfold projectHeight; omega)
  rcases possibilities I z b with ht|hb
  · change t = 0 at ht
    exact ⟨1,Scale.one.mono (Nat.zero_le _),by rw [ht]; exact .zero ..⟩
  apply solve hd h ha hp (Scale.den b) _ hs
  rcases hb with hb|hb
  · rw [show I.usage z t=b from hb]
    exact OnGrid.self _
  rw [show I.usage z t=0 from hb]
  exact .zero ..
end BudgetProjection
end ConstrainedForest.PT
