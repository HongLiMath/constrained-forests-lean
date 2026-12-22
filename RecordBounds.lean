import StepRecords
/-! Separate valid binary, valid regional, and failed tests. All three inherit the same unit budget. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

theorem binary_nn (j : Nat) (ho : o ∈ ascent (H.sourceBook L a) q) :
    0 ≤ H.binaryWeight d M L a j q S o := by
  unfold binaryWeight
  split <;> first | exact Rat.le_refl | exact t.real_nn h j ho

theorem binary_le (j : Nat) (ho : o ∈ ascent (H.sourceBook L a) q) :
    H.binaryWeight d M L a j q S o ≤ H.progressAt d M L a j q S o := by
  unfold binaryWeight
  split <;> first | exact t.real_le h j ho | exact t.progress_nn h j ho

theorem binary_total (hq : q ∈ H.ordList L a) (j : Nat) :
    rs (ascent (H.sourceBook L a) q) (H.binaryWeight d M L a j q S) ≤ 1 :=
  Rat.le_trans (rs_mono fun _ ho => t.binary_le h _ ho) (t.progress_max h hq j)

theorem region_nn (j : Nat) (ho : o ∈ ascent (H.sourceBook L a) q) :
    0 ≤ H.regionWeight d M L a j q S o := by
  unfold regionWeight
  split <;> first | exact Rat.le_refl | exact t.real_nn h j ho

theorem region_le (j : Nat) (ho : o ∈ ascent (H.sourceBook L a) q) :
    H.regionWeight d M L a j q S o ≤ H.progressAt d M L a j q S o := by
  unfold regionWeight
  split <;> first | exact t.real_le h j ho | exact t.progress_nn h j ho

theorem region_total (hq : q ∈ H.ordList L a) (j : Nat) :
    rs (ascent (H.sourceBook L a) q) (H.regionWeight d M L a j q S) ≤ 1 :=
  Rat.le_trans (rs_mono fun _ ho => t.region_le h _ ho) (t.progress_max h hq j)

theorem invalid_nn (j : Nat) (ho : o ∈ ascent (H.sourceBook L a) q) :
    0 ≤ H.invalidWeight d M L a j q S o := by
  unfold invalidWeight
  split <;> first | exact Rat.le_refl | exact t.real_nn h j ho

theorem invalid_le (j : Nat) (ho : o ∈ ascent (H.sourceBook L a) q) :
    H.invalidWeight d M L a j q S o ≤ H.progressAt d M L a j q S o := by
  unfold invalidWeight
  split <;> first | exact t.real_le h j ho | exact t.progress_nn h j ho

theorem invalid_total (hq : q ∈ H.ordList L a) (j : Nat) :
    rs (ascent (H.sourceBook L a) q) (H.invalidWeight d M L a j q S) ≤ 1 :=
  Rat.le_trans (rs_mono fun _ ho => t.invalid_le h _ ho) (t.progress_max h hq j)

theorem region_pos (ho : o ∈ ascent (H.sourceBook L a) q)
    (hp : 0 < H.regionWeight d M L a j q S o) :
    sourceFlag L a o.parent.top=false ∧ H.sparseAt d M L a S o.parent.top=true ∧
    H.augTrace d M L a S q o.child < betaAt j := by
  simp only [regionWeight,Bool.and_eq_true,Bool.not_eq_true'] at hp
  split at hp
  · rename_i he
    exact ⟨he.1,he.2,(t.real_pos h ho hp).1⟩
  exact False.elim (Rat.not_lt.mpr Rat.le_refl hp)

theorem binary_pos (ho : o ∈ ascent (H.sourceBook L a) q)
    (hp : 0 < H.binaryWeight d M L a j q S o) :
    sourceFlag L a o.parent.top=true ∧ H.cleanAt d M L a S o.parent.top=true ∧
    H.augTrace d M L a S q o.child < betaAt j ∧
    H.augTrace d M L a S q o.parent.top < H.augTrace d M L a S q o.child + etaAt j := by
  simp only [binaryWeight,Bool.and_eq_true] at hp
  split at hp
  · rename_i he
    obtain ⟨hx,hl⟩ := t.real_pos h ho hp
    exact ⟨he.1,he.2,hx,Rat.not_le.mp fun hy =>
      Bool.noConfusion (hl.symm.trans (largeAt_iff.mpr ⟨he.1,hx,hy⟩))⟩
  exact False.elim (Rat.not_lt.mpr Rat.le_refl hp)

end Sampled
end ConstrainedForest.Instance.TrailSystem
