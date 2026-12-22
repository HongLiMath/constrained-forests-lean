import MatchingFeasible
/-! Counting unmarked endpoints lost to marked neighbors.
Each discarded cheap edge has at most one unmarked endpoint. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Kruskal
namespace Matching
variable {α β : Type} {xs : List α} {V : List β} {hit : α → β → Bool} {m : List α}
theorem Integral.count (h : Integral xs V hit m) (he : ∀ e ∈ xs, ends V hit e = 2) :
    2*(m.length:Rat) ≤ (V.length:Rat) := by
  have hu : rs V (fun v => rs m (fun e => ind (hit e v))) ≤ rs V (fun _ => 1) :=
    rs_mono h.degree
  rw [rs_swap V m (fun v e => ind (hit e v)),rs_const,Rat.mul_one] at hu
  change rs m (ends V hit) ≤ _ at hu
  rw [rs_congr (g:=fun _ => 2) (fun i hi => he i (h.edges _ hi)),rs_const,Rat.mul_comm] at hu
  exact hu

theorem endpoint_arith (a b : Nat) (h : (a:Rat)+(b:Rat) = 2) :
    (a:Rat) ≤ 2*ind (decide ((a:Rat)=2))+(b:Rat) := by
  have hn : a+b=2 := by exact_mod_cast h
  by_cases he : a=2
  · have hb : b=0 := by omega
    rw [he,hb]; decide +kernel
  · have ha : a ≤ b := by omega
    exact Rat.le_trans (Rat.natCast_le_natCast.mpr ha)
      ((show ∀ x y : Rat, 0 ≤ x → y ≤ 2*x+y by intros; grind) _ _ (ind_nonneg _))

theorem endpoint_split {A B : List β} {e : α}
    (h : ends A hit e + ends B hit e = 2) :
    ends A hit e ≤ 2*ind (decide (ends A hit e=2)) + ends B hit e := by
  unfold ends at h ⊢
  simp only [rs_ind] at h ⊢
  exact endpoint_arith _ _ h

theorem lost_degree {A B : List β} {r : α → Rat} (hr : Nonnegative xs r)
    (h : ∀ e ∈ xs, ends A hit e + ends B hit e = 2) :
    rs A (incidences xs hit r) ≤
      2*rs (xs.filter fun e => decide (ends A hit e = 2)) r + rs B (incidences xs hit r) := by
  rw [count_incident,count_incident,rs_filter,← rs_smul,← rs_add]
  apply rs_mono
  intro i hi
  have ht := Rat.mul_le_mul_of_nonneg_left (endpoint_split (h i hi)) (hr _ hi)
  rw [Rat.mul_add,← Rat.mul_assoc,Rat.mul_comm (r i) 2,Rat.mul_assoc,
    Rat.mul_comm (r i) (ind _)] at ht
  exact ht
end Matching

theorem unmatched_arith {k m b a l x v : Rat}
    (hv : 0 < v) (hm : 0 ≤ m) (hb : a+m=k)
    (hl : 2*l ≤ a) (hx : a*(2-v) ≤ 2*x+b) (ht : x ≤ l*(2+2*v)) :
    k - 2*l ≤ m + 3/2*v*k + b/2 := by
  have hh : 2*(3/2*v*k) = 3*(v*k) := by
    rw [← Rat.mul_assoc,← Rat.mul_assoc,twice_half,Rat.mul_assoc]
  have := twice_half b
  have := Rat.mul_le_mul_of_nonneg_left hl (Rat.le_of_lt hv)
  have := Rat.mul_nonneg (Rat.le_of_lt hv) hm
  have := congrArg (v*·) hb
  dsimp only at this
  grind
end ConstrainedForest
