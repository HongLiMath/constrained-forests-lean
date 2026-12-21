import Zones
/-! The capacity of each strip, including interfaces exposed by earlier
deletions. No metric or acyclicity assumption is needed for this estimate. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet

theorem good_p_arith {l r p : Rat} (hl : 0 < l) (hr : r < 2-l) (h : p-r/2 ≤ l) : p ≤ 1+l := by
  have := twice_half r
  grind
theorem trim_calc {l a b c p : Rat} (ht : 2-l ≤ b) (hp : p ≤ 1+l)
    (h : a+b=2*p+c) : a ≤ c+3*l := by grind
theorem two_trims {l r a b c : Rat} (hl : 0 < l) (hr : r < 2-l)
    (h1 : a ≤ r+l) (h2 : b ≤ a+3*l) (h3 : c ≤ b+3*l) : c ≤ 2+7*l := by grind
theorem strip_calc {l r a b : Rat} (hl : 0 < l) (hr : r ≤ 2+7*l)
    (hh : 2-l ≤ a+b ∧ 2-l ≤ a+r-b) : 1-5*l ≤ a := by grind

namespace Instance
variable (I : Instance)
theorem p_mono {U V : I.Cut} {y : I.Point} (hy : ∀ e, 0 ≤ y e)
    (h : sub V U) (X : I.Cut) : I.pCut V y X ≤ I.pCut U y X := by
  apply rs_mono_fin
  intro e
  cases he : I.inner V e with
  | false =>
    simp only [Bool.false_eq_true,if_false]
    split
    · exact Rat.mul_nonneg (hy _) (ind_nonneg _)
    · exact Rat.le_refl
  | true =>
    have ht : I.inner U e = true := by
      simp only [inner,Bool.and_eq_true] at he ⊢
      exact ⟨h _ he.1,h _ he.2⟩
    rw [ht]
    exact Rat.le_refl

theorem trim_eq (K X : I.Cut) (y : I.Point) :
    I.capY y (diff K X) + I.capY y (cap K X) = 2*I.pCut K y X + I.capY y K := by
  rw [I.other_partition,I.cut_partition]
  grind

namespace Site
variable {I : Instance} (w : I.Site)
theorem span_compl {X : I.Cut} (h : w.spans X) : w.spans (compl X) := by
  obtain ⟨⟨a,ha,hx⟩,b,hb,hy⟩ := h
  exact ⟨⟨_,hb,by simp [compl,hy]⟩,_,ha,by simp [compl,hx]⟩

theorem lower_terminal_cut {X : I.Cut} (h : w.Good) (hx : sub X w.U) (hs : w.spans X) :
    thresholdCF ≤ I.capY w.y X := by
  have hh := (h.span_bounds hs).1
  change thresholdCF ≤ I.pCut w.U w.y X + I.aCut w.U w.y X at hh
  rw [← I.cut_partition] at hh
  have he : cap w.U X = X := by
    apply BSet.ext
    exact fun v => ⟨fun hv => ((Bool.and_eq_true _ _).mp hv).2,
      fun hv => (Bool.and_eq_true _ _).mpr ⟨hx v hv,hv⟩⟩
  rwa [he] at hh

theorem span_cut {d : Slice} (h : w.Good) (hd : d ∈ w.cuts) : w.spans (w.high d) :=
  h.span_level (.inl rfl) (Rat.le_of_lt (w.cut_pos hd)) (w.cut_spec.mp hd).2.1
theorem good_p {d : Slice} (h : w.Good) (hd : d ∈ w.cuts) : w.p (w.high d) ≤ 1+lambdaCF := by
  obtain ⟨_,hs,hp⟩ := w.cut_spec.mp hd
  rw [horLoss,below,decide_eq_true hs,ind_true,Rat.one_mul] at hp
  exact good_p_arith lambda_pos h.cut_lt hp

def Side (X : I.Cut) := X = nil ∨ (w.spans X ∧ w.p X ≤ 1+lambdaCF)
theorem sides (h : w.Good) (u : I.Vertex) : w.Side (w.lowSide u) ∧ w.Side (w.highSide u) := by
  constructor
  · rcases w.lower_witness u with h0 | ⟨d,hd,he⟩
    · exact Or.inl h0
    · rw [he]
      refine .inr ⟨w.span_compl (w.span_cut h hd),?_⟩
      unfold p
      rw [I.p_compl]
      exact w.good_p h hd
  · rcases w.upper_witness u with h0 | ⟨d,hd,he⟩
    · exact Or.inl h0
    · rw [he]
      exact .inr ⟨w.span_cut h hd,w.good_p h hd⟩

namespace Narrow
variable {w : I.Site} (h : w.Narrow)
include h
theorem trim {K X : I.Cut} (hk : sub K w.U)
    (keep : ∀ v, w.P v = true → X v = true → K v = true) (hs : w.Side X) :
    I.capY w.y (diff K X) ≤ I.capY w.y K + 3*lambdaCF := by
  rcases hs with rfl | ⟨hspan,hp⟩
  · have hz : diff K nil = K := by funext v; simp [diff,nil]
    rw [hz]
    exact (show ∀ a l : Rat, 0 < l → a ≤ a+3*l by intros; grind) _ _ lambda_pos
  · have hb : w.spans (cap K X) := by
      obtain ⟨⟨a,ha,hx⟩,b,hb,hy⟩ := hspan
      exact ⟨⟨_,ha,by simp [cap,keep a ha hx,hx]⟩,_,hb,by simp [cap,hy]⟩
    have hsub : sub (cap K X) w.U := fun v hv => hk _ ((Bool.and_eq_true _ _).mp hv).1
    exact trim_calc (w.lower_terminal_cut h.toGood hsub hb)
      (Rat.le_trans (I.p_mono h.toGood.nonneg hk X) hp) (I.trim_eq K X w.y)

theorem retained_cap (u : I.Vertex) : I.capY w.y (w.retained u) ≤ 2+7*lambdaCF := by
  obtain ⟨hl,hr⟩ := w.sides h.toGood u
  have h1 := h.trim w.kept_sub (fun v hv _ => h.retained v hv) hl
  have hs : sub (diff w.kept (w.lowSide u)) w.U :=
    fun v hv => w.kept_sub v ((Bool.and_eq_true _ _).mp hv).1
  have h2 := h.trim hs (fun v hv he => (Bool.and_eq_true _ _).mpr ⟨h.retained v hv,
    by simp [disj_symm (w.sides_disj u) v he]⟩) hr
  rw [w.retained_eq]
  exact two_trims lambda_pos h.toGood.cut_lt h.new_exterior h1 h2

theorem strip_cap {v : I.Vertex} (hv : w.used v = true) :
    I.capY w.y (w.strip v) ≤ 2+7*lambdaCF := by
  obtain ⟨u,_,rfl⟩ := w.zones.onto_iff.mp hv
  exact h.retained_cap u

theorem internal_cut {v a b : I.Vertex} {X : I.Cut}
    (ha : I.terminalsIn (w.strip v) a = true) (hb : I.terminalsIn (w.strip v) b = true)
    (hx : X a = true) (hy : X b = false) :
    thresholdCF ≤ I.pCut (w.strip v) w.y X + I.aCut (w.strip v) w.y X ∧
    1-5*lambdaCF ≤ I.pCut (w.strip v) w.y X := by
  let V := w.strip v
  obtain ⟨hu,ht⟩ := (I.trace_in V a).mp ha
  obtain ⟨hw,ht'⟩ := (I.trace_in V b).mp hb
  have hh : w.P a = true := (I.trace_in _ _).mpr ⟨w.strip_sub v a hu,ht⟩
  have hk : w.P b = true := (I.trace_in _ _).mpr ⟨w.strip_sub v b hw,ht'⟩
  have hv : w.used v = true := w.zones.onto_iff.mpr ⟨a,hh,(w.strip_iff.mp hu).2⟩
  have h1 := w.lower_terminal_cut (X:=cap V X) h.toGood
    (fun i hi => w.strip_sub v i ((Bool.and_eq_true _ _).mp hi).1)
    ⟨⟨_,hh,by simp [cap,hu,hx]⟩,_,hk,by simp [cap,hy]⟩
  have h2 := w.lower_terminal_cut (X:=diff V X) h.toGood
    (fun i hi => w.strip_sub v i ((Bool.and_eq_true _ _).mp hi).1)
    ⟨⟨_,hk,by simp [diff,hw,hy]⟩,_,hh,by simp [diff,hx]⟩
  rw [I.cut_partition] at h1
  rw [I.other_partition] at h2
  exact ⟨h1,strip_calc lambda_pos (h.strip_cap hv) ⟨h1,h2⟩⟩
end Narrow
end Site
end Instance
end ConstrainedForest
