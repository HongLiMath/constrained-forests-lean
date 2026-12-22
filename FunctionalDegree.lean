import TenLeaves
/-! On any sublist of a functional digraph some vertex has at most
one incoming arc. Self-arrows are permitted and need no constraint. -/
set_option autoImplicit false
namespace ConstrainedForest.Pointing
variable {α : Type} [DecidableEq α] (f : α → α) (V : List α)
def inbound (x : α) := V.filter (fun a => decide (f a=x))
def light := V.find? fun a => decide ((inbound f V a).length ≤ 1)

variable {f V} {a b : α}
theorem tally (f : α → α) (hd : V.Nodup) :
    rs V (fun x => ((inbound f V x).length:Rat)) ≤ (V.length:Rat) := by
  simp only [inbound,← rs_ind]
  rw [rs_swap V V (fun x i => ind (decide (f i=x))),← Rat.mul_one (V.length:Rat),← rs_const]
  apply rs_mono
  intro i _
  by_cases h : f i ∈ V
  · rw [rs_single hd h (fun _ _ hn => by simp [Ne.symm hn])]
    simp [Rat.le_refl]
  · rw [rs_eq_zero]
    · decide +kernel
    · intro x hx
      have hn : f i ≠ x := by rintro rfl; contradiction
      simp [hn]

theorem escape (f : α → α) (hd : V.Nodup) (hn : V ≠ []) : ∃ a, light f V = some a := by
  cases he : light f V with
  | some x => exact ⟨_,rfl⟩
  | none =>
    have h1 : rs V (fun _ => 2) ≤ rs V (fun x => ((inbound f V x).length:Rat)) := by
      apply rs_mono
      intro x hx
      have ht := List.find?_eq_none.mp he x hx
      simp only [decide_eq_true_eq] at ht
      exact Rat.natCast_le_natCast.mpr (show 2 ≤ (inbound f V x).length by omega)
    rw [rs_const] at h1
    have ht := Rat.le_trans h1 (tally f hd)
    have h2 : (1:Rat) ≤ (V.length:Rat) :=
      Rat.natCast_le_natCast.mpr (List.length_pos_iff.mpr hn)
    grind

theorem light_spec (h : light f V = some a) :
    a ∈ V ∧ (inbound f V a).length ≤ 1 :=
  ⟨List.mem_of_find?_eq_some h,of_decide_eq_true (List.find?_some (p:=fun x => decide ((inbound f V x).length ≤ 1)) h)⟩

theorem only_incoming (h : light f V = some a) (hb : b ∈ V) (he : f b=a) :
    (inbound f V a).headD a = b := by
  have ht := (light_spec h).2
  have hm : b ∈ inbound f V a := List.mem_filter.mpr ⟨hb,decide_eq_true he⟩
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp
    (Nat.le_antisymm ht (List.length_pos_of_mem hm))
  rw [hx] at hm ⊢
  exact (List.mem_singleton.mp hm).symm

def third (i j : Nat) : Nat :=
  if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2
theorem third_spec (i j : Nat) : third i j ≤ 2 ∧ third i j ≠ i ∧ third i j ≠ j := by
  unfold third; split <;> repeat' first | omega | split
end ConstrainedForest.Pointing
