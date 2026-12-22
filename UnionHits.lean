import StrandSpec
/-! Membership and crossing for unions of child masks. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Planar Kruskal Off BSet
variable {n : Nat} {V U W : List (Mask n)} {A B C : Mask n} {P : Mask n} {x y : Node n}
theorem Strata.unite_append (U V : List (Mask n)) :
    unite (U++V) = cup (unite U) (unite V) := by
  funext i
  simp [unite,cup,List.any_append]
theorem Strata.up_unite : up (unite U) x = true ↔ ∃ A ∈ U, up A x = true := by
  cases x with
  | none => simp [up]
  | some i => exact in_unite
theorem Strata.up_append (U V : List (Mask n)) (x : Node n) :
    up (unite (U++V)) x = (up (unite U) x || up (unite V) x) := by
  rw [unite_append]
  cases x <;> rfl
theorem Strata.unite_included (hu : InSet V U) : sub (unite U) (unite V) := by
  apply unite_sub
  exact fun _ ha => sub_unite (hu _ ha)

theorem Strata.Disjoint_unions (h : Division P V) (hu : InSet V U) (hw : InSet V W)
    (hd : ∀ A ∈ U, A ∉ W) : disj (unite U) (unite W) := by
  intro i hi
  obtain ⟨A,ha,hx⟩ := in_unite.mp hi
  apply Bool.eq_false_iff.mpr
  intro hh
  obtain ⟨B,hb,hy⟩ := in_unite.mp hh
  exact hd A ha ((h.separate _ (hu A ha) _ (hw B hb) i hx hy).symm ▸ hb)

namespace Instance.TrailSystem
variable {I : Instance} {U V : Position I} {e : Link I}
theorem Link.union_child (he : e.across (unite U) = true) :
    ∃ A ∈ U, e.across A = true := by
  unfold across at he
  cases hx : up (unite U) e.src with
  | true =>
    obtain ⟨A,ha,hm⟩ := up_unite.mp hx
    have hh : up A e.dst = false := Bool.eq_false_iff.mpr fun hy => by
      have hf : up (unite U) e.dst = true := up_unite.mpr ⟨A,ha,hy⟩
      simp [hx,hf] at he
    exact ⟨A,ha,by simp [across,hm,hh]⟩
  | false =>
    have hy : up (unite U) e.dst = true := by grind
    obtain ⟨A,ha,hm⟩ := up_unite.mp hy
    have hh : up A e.src = false := Bool.eq_false_iff.mpr fun hz =>
      Bool.noConfusion (hx.symm.trans (up_unite.mpr ⟨A,ha,hz⟩))
    exact ⟨A,ha,by simp [across,hm,hh]⟩

theorem Link.both_sides (he : both (unite (U++V)) e.src e.dst = true)
    (hd : disj (unite U) (unite V)) :
    e.across (unite U) = e.across (unite V) := by
  have h1 := up_disj (I:=I) hd e.src
  have h2 := up_disj (I:=I) hd e.dst
  rw [Strata.both,up_append,up_append] at he
  unfold across
  grind
end Instance.TrailSystem
end ConstrainedForest
