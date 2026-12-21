import Breadth
/-! Finite sampling with explicit ball size, diameter and probability.
All three offsets may be shared across the clusters of a round. -/
set_option autoImplicit false
namespace ConstrainedForest.Planar
open Kruskal

abbrev Roll := Shift × Shift × Shift
def rolls : List Roll := shifts.flatMap fun i => shifts.flatMap fun j => shifts.map fun l => (i,j,l)
theorem rolls_sum (f : Roll → Rat) : rs rolls f =
    rs shifts (fun i => rs shifts (fun j => rs shifts (fun l => f (i,j,l)))) := by
  simp only [rolls,rs_flat,rs_map]
theorem shifts_sum (z : Rat) : rs shifts (fun _ => z) = 16*z := by
  rw [rs_const,shifts,List.length_finRange,Rat.natCast_ofNat]
theorem rolls_total (z : Rat) : rs rolls (fun _ => z) = 4096*z := by
  rw [rolls_sum]
  simp only [shifts_sum]
  grind

variable {V : Type} {k : Nat}
def success (k : Nat) (A : Round V) (B : Shift → Round V) (C : Shift → Shift → Round V)
    (x : V) (r : Roll) :=
  buffered k (A.layer x) r.1 && buffered k ((B r.1).layer x) r.2.1 &&
  buffered k ((C r.1 r.2.1).layer x) r.2.2
theorem both (a b : Bool) : ind (a && b) = ind a * ind b := by cases a <;> cases b <;> simp
theorem success_total (k : Nat) (A : Round V) (B : Shift → Round V)
    (C : Shift → Shift → Round V) (x : V) :
    rs rolls (fun r => ind (success k A B C x r)) = 2744 := by
  rw [rolls_sum]
  simp only [success,both,rs_smul,rs_mul,buffered_total]
  decide +kernel

variable {n : Nat}
structure Patch (n : Nat) where
  keep : Mask n
  cell : Cluster (Fin n)
structure GoodPatch (P : Mask n) (d : Table n) (s : Rat) (R : Patch n) : Prop where
  eqv : Equivalence R.cell
  short : ∀ {x y}, P x = true → P y = true → R.cell x y → d x y ≤ 40000*s
  padded : ∀ {x y}, P x = true → P y = true → R.keep x = true → d x y ≤ 24*s → R.cell x y

def Padded (P : Mask n) (d : Table n) : Prop :=
  ∀ s : Rat, 0 < s → ∃ F : Roll → Patch n, (∀ r, GoodPatch P d s (F r)) ∧
    ∀ x, P x = true → rs rolls (fun r => ind ((F r).keep x)) = 2744

theorem scale_ball {x s : Rat} {j k m : Nat} (hm : 0 < m) (hs : s*(m:Rat)=(k:Rat))
    (he : (j:Rat) = x*(m:Rat)) (hl : x ≤ 24*s) : j ≤ 24*k := by
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul,Rat.natCast_ofNat,he,← hs,← Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right hl (Rat.le_of_lt (Rat.natCast_pos.mpr hm))
theorem scale_diameter {x s : Rat} {j k m : Nat} (hm : 0 < m) (hs : s*(m:Rat)=(k:Rat))
    (he : (j:Rat) = x*(m:Rat)) (hl : j ≤ 36*(800*k)) : x ≤ 40000*s := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hm)
  rw [← he,Rat.mul_assoc,hs,← Rat.natCast_ofNat (a:=40000),← Rat.natCast_mul]
  exact Rat.natCast_le_natCast.mpr (show j ≤ 40000*k by omega)

variable {P : Mask n} {π : Drawing} {xs : List (Mask n)} {w : Mask n → Rat}
theorem Tree.padded (ha : Arrangement π) (hg : OneSum π) (hd : KPR π)
    (h : Tree P xs) (hw : ∀ X ∈ xs, 0 ≤ w X) : Padded P (splitDist xs w) := by
  intro s hs
  obtain ⟨m,k,hm,hk,he,V,d,f,hp,hf⟩ := h.realize ha hg hw hs
  obtain ⟨A,B,C,hA,hB,hC,ht⟩ := hd hp k hk
  let F : Roll → Patch n := fun r =>
    ⟨fun x => success k A B C (f x) r,fun x y => (C r.1 r.2.1).parts r.2.2 (f x) (f y)⟩
  refine ⟨F,?_,fun x _ => success_total _ _ _ _ _⟩
  rintro ⟨i,j,l⟩
  have eqv := (hC i j).eqv l
  refine ⟨⟨fun x => eqv.refl (f x),fun h => eqv.symm h,fun h k => eqv.trans h k⟩,?_,?_⟩
  · intro x y hx hy hc
    exact scale_diameter hm he (hf x y hx hy) (ht i j l _ _ hc)
  · intro x y hx hy hh hc
    change success k A B C (f x) (i,j,l) = true at hh
    simp only [success,Bool.and_eq_true] at hh
    have h0 : Equivalence (initial V) := ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩
    have h1 := hA.preserve hp.toUnit hk h0 (x:=f x) (fun _ _ => trivial) hh.1.1
    have h2 := (hB i).preserve hp.toUnit hk (hA.eqv i) h1 hh.1.2
    have h3 := (hC i j).preserve hp.toUnit hk ((hB i).eqv j) h2 hh.2
    exact h3 _ (scale_ball hm he (hf x y hx hy) hc)
end ConstrainedForest.Planar
