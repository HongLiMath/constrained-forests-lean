import MixedBudget
/-! A deterministic scan over proper nonsingleton unions. It is called only at bounded arity. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open Planar BSet FG Strata
variable {n : Nat} {P A B D : Mask n} {V S U W : List (Mask n)} {G : FG.Graph (Mask n)}
    {L R : Book n} {p e t : Rat} {w : Mask n → Mask n → Rat} {h : Mask n → Rat}
    {tip ok : Mask n → Prop} {rule : Branch n → Prop} {q : Branch n} {k : Nat}

variable {z b : Rat} {K : Nat}

def weakSet (h : Mask n → Rat) (t : Rat) (V : List (Mask n)) :=
  if V.length ≤ 24 then
    (choices V).find? fun S =>
      decide (2 ≤ S.length) && decide (S.length < V.length) && decide (h (unite S) ≤ 2+t)
  else none

theorem weak_found (hd : V.Nodup) (hw : weakSet h t V=some S) :
    Subfamily V S ∧ 2 ≤ S.length ∧ S.length < V.length ∧ h (unite S) ≤ 2+t := by
  unfold weakSet at hw
  split at hw
  case isFalse => contradiction
  have hf := List.find?_some hw
  simp only [Bool.and_eq_true,decide_eq_true_iff] at hf
  exact ⟨chosen_sub hd (List.mem_of_find?_eq_some hw),hf.1.1,hf.1.2,hf.2⟩

theorem weak_absent (hd : V.Nodup) (hk : V.length ≤ 24) (hw : weakSet h t V=none)
    (hc : ∀ S, Subfamily V S → cut h w S = h (unite S)) : Gap V h w t := by
  rw [weakSet,if_pos hk] at hw
  intro U hu hm hl
  obtain ⟨W,hw',he,hs⟩ := ordered_copy hd hu
  have hi : unite U=unite W := BSet.ext fun x =>
    ⟨unite_included (fun a ha => (he a).mp ha) x,unite_included (fun a ha => (he a).mpr ha) x⟩
  rw [hc _ hu,hi]
  apply Rat.le_of_lt
  apply Rat.not_le.mp
  intro hh
  exact List.find?_eq_none.mp hw _ hw' (by simp [←hs,hm,hl,hh])

def splitOnce (h : Mask n → Rat) (t : Rat) (q : Branch n) :=
  match weakSet h t q.kids with
  | none => [q]
  | some S => [⟨q.top,shrink q.kids S,q.p⟩,onSet q.p S]

theorem split_length : 1 ≤ (splitOnce h t q).length ∧
    ((splitOnce h t q).length = 1 → weakSet h t q.kids=none) := by
  rw [splitOnce]; split <;> simp_all
end ConstrainedForest.Cuts
