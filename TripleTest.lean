import ColorRows
/-! The triple test is evaluated on original vertices. Its three sets
are the two tagged classes and the entire remaining background. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open Paint BSet Kruskal
variable {I : Instance} {C : I.Vertex → Color 2} {y : I.Point}

theorem hit_le (hr : I.allRequired (cellOf (completeColor C)) = true) (e : Fin I.m) :
    ind ((I.pack (completeColor C) hr).hits e) ≤ ink (C (I.left e)) (C (I.right e)) := by
  by_cases he : C (I.left e) = C (I.right e)
  · have hh : ∀ i, I.cutBit ((I.pack (completeColor C) hr).part i) e = false := by
      intro i
      simp [cutBit,pack,cellOf,completeColor,he]
    simp [Packing.hits,Packing.num,hh,he,Rat.le_refl]
  · rw [ink_one he]; exact ind_le _

theorem triple_test (ht : I.Tested y (I.tripleRows C)) (hn : ∀ e, 0 ≤ y e)
    (h0 : I.f (cellOf C 0) = true) (h1 : I.f (cellOf C 1) = true)
    (h2 : I.f (cup (cellOf C 0) (cellOf C 1)) = true) :
    4 ≤ rs (List.finRange I.m) (fun e => y e * ink (C (I.left e)) (C (I.right e))) := by
  have hr := require_two h0 h1 h2
  rw [tripleRows,dif_pos hr] at ht
  have hh := ht _ List.mem_cons_self
  change 2*((2:Nat):Rat) ≤ rs (List.finRange I.m) (fun e =>
    y e * ((bit ((I.pack (completeColor C) hr).hits e)):Rat)) at hh
  rw [show (2:Rat)*((2:Nat):Rat) = 4 by decide +kernel] at hh
  apply Rat.le_trans hh
  apply rs_mono_fin
  intro e
  rw [bit_cast]
  exact Rat.mul_le_mul_of_nonneg_left (hit_le hr e) (hn e)

namespace TrailSystem
variable {H : I.TrailSystem} {d : Table I.n} {M : Engine I} {s : I.Site} {l : Nat}
    {X : Fin l → I.Cut} {A : Palette I (Color l)} {w : Color l → Color l → Rat}

structure Marking (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (X : Fin l → I.Cut) :
    Prop where
  apart : Paint.apart X
  small : ∀ i, X i ∈ H.smallCuts M

variable (h : H.Arena d M s) (hx : H.Marking d M X)
include h hx
theorem Arena.trace_match (ha : A.Fits H d w) (he : A.terminal = hue X)
    (i : Fin l) (a : I.Vertex) (ht : Proper.terminal I.f a = true) :
    cellOf (A.original H d none) i a = X i a := by
  cases hk : H.K a with
  | true =>
    rw [cellOf,ha.original none h.placed (h.inside a ht hk),he]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,hue_iff hx.apart]
  | false =>
    have hz : X i a = false := Bool.eq_false_iff.mpr fun hh =>
      Bool.noConfusion (hk.symm.trans (h.placed.contained a
        (((h.placed.in_small h.ready).mp (hx.small i)).1 a hh)))
    simp [cellOf,Palette.beyond none hk,hz]

theorem Arena.single_req (ha : A.Fits H d w) (he : A.terminal = hue X) (i : Fin l) :
    I.f (cellOf (A.original H d none) i) = I.f (X i) :=
  I.proper.trace_congr (h.trace_match hx ha he i)
theorem Arena.joint_req (ha : A.Fits H d w) (he : A.terminal = hue X) (i j : Fin l) :
    I.f (cup (cellOf (A.original H d none) i) (cellOf (A.original H d none) j)) =
    I.f (cup (X i) (X j)) :=
  I.proper.trace_congr fun a ht => by rw [cup,cup,h.trace_match hx ha he i a ht,
    h.trace_match hx ha he j a ht]
end TrailSystem
end ConstrainedForest.Instance
