import SubsetMenu
/-! Density perturbed by a linear cardinality penalty. The optimizer has uniform slack on every proper subset. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

def density (w : α → α → Rat) (U : List α) := vol w U U / (2*((U.length:Rat)-1))
def penalty (w : α → α → Rat) (t : Rat) (U : List α) :=
  (U.length:Rat)*t - density w U
def contenders (V : List α) := (choices V).filter fun S => decide (2 ≤ S.length)
def densest (V : List α) (w : α → α → Rat) (t : Rat) :=
  (argmin (penalty w t) (contenders V)).getD V

structure Selected (V : List α) (w : α → α → Rat) (t : Rat) (S : List α) : Prop where
  inside : Subfamily V S
  many : 2 ≤ S.length
  best : ∀ U, Subfamily V U → 2 ≤ U.length → penalty w t S ≤ penalty w t U

theorem same_density (hd : V.Nodup) (hu : U.Nodup) (he : ∀ a, a ∈ V ↔ a ∈ U)
    (hl : V.length=U.length) (w : α → α → Rat) :
    density w V = density w U := by
  unfold density vol
  rw [hl,same_sum hd hu he]
  exact congrArg (· / (2*((U.length:Rat)-1))) (rs_congr fun _ _ => same_sum hd hu he _)

theorem select_spec [DecidableEq α] (hd : V.Nodup) (hm : 2 ≤ V.length)
    (w : α → α → Rat) (t : Rat) : Selected V w t (densest V w t) := by
  have hv : V ∈ contenders V := List.mem_filter.mpr ⟨all_chosen _,decide_eq_true hm⟩
  obtain ⟨S,hs⟩ := argmin_exists (w:=penalty w t) ⟨_,hv⟩
  rw [densest,hs,Option.getD_some]
  obtain ⟨he,hi⟩ := argmin_spec hs
  obtain ⟨ha,hb⟩ := List.mem_filter.mp he
  refine ⟨chosen_sub hd ha,of_decide_eq_true hb,?_⟩
  intro U hu hl
  obtain ⟨W,hw,h1,h2⟩ := ordered_copy hd hu
  have h3 : penalty w t U = penalty w t W := by
    rw [penalty,penalty,same_density hu.unique (chosen_sub hd hw).unique h1 h2,h2]
  rw [h3]
  exact hi W (List.mem_filter.mpr ⟨hw,decide_eq_true (h2 ▸ hl)⟩)
end ConstrainedForest.Cuts
