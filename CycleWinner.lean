import Heaviest
/-! Select the heaviest prefix color simultaneously in every cycle class. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

variable [DecidableEq α]

def colorSet (T S C : Graph α) (d : BSet α → Bool) (p : Edge α → Rat) :=
  C.filter fun i => Heaviest.chosen (sameTone V T d)
    (Bundle.group (code V T S) C (code V T S i)) p i

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

variable {Z : BSet α} {d : BSet α → Bool} {i j k a : Edge α}

variable {C D : Graph α} {p : Edge α → Rat} {q : Nat} {u : List Bool}

namespace Palette
variable (h : Palette V T S C d q)
include h

theorem mass (hp : ∀ i ∈ C, 0 ≤ p i) :
    rs C p ≤ (q:Rat)*rs (colorSet V T S C d p) p := by
  let K := code V T S
  let f := fun i => ind (Heaviest.chosen (sameTone V T d)
    (Bundle.group K C (K i)) p i)*p i
  rw [colorSet,rs_filter]
  change rs C p ≤ (q:Rat)*rs C f
  rw [← Bundle.sum_groups K C p,← Bundle.sum_groups K C f,← rs_smul]
  apply rs_mono
  intro u _
  let B := Bundle.group K C u
  have hh : ∀ i ∈ B, i ∈ C ∧ code V T S i=u := fun _ hi => (Bundle.mem_group K C).mp hi
  have hr : ∀ i ∈ B, sameTone V T d i i := fun _ _ => sameTone.self h.requirement _
  have hq : (reps (sameTone V T d) B).length ≤ q := h.few u _
    (fun i hi => hh _ (reps_sub (sameTone V T d) B i hi)) (reps_sep _ _)
  have he : rs B f=rs B (fun i => ind (Heaviest.chosen (sameTone V T d) B p i)*p i) := by
    apply rs_congr
    intro i hi
    have hu : K i=u := (hh _ hi).2
    unfold f
    rw [hu]
  exact Rat.le_trans (Heaviest.price hr (fun _ hi => hp _ (hh _ hi).1) hq)
    (by rw [← he];exact Rat.le_refl)

theorem uniform (hi : i ∈ colorSet V T S C d p) (hj : j ∈ colorSet V T S C d p)
    (he : code V T S i=code V T S j) : sameTone V T d i j := by
  obtain ⟨hi,hi'⟩ := List.mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := List.mem_filter.mp hj
  rw [← he] at hj'
  let B := Bundle.group (code V T S) C (code V T S i)
  let R := sameTone V T d
  cases hw : Heaviest.winner R B p with
  | none =>
    change Heaviest.chosen R B p i=true at hi'
    simp [Heaviest.chosen,hw] at hi'
  | some k =>
    obtain ⟨hk,hk'⟩ := (Bundle.mem_group _ _).mp (Heaviest.member hw)
    have ht : sameTone V T d j k := (Heaviest.relation hw).mp hj'
    exact h.transitive hi hk hj hk'.symm he ((Heaviest.relation hw).mp hi') ht.symm

#print axioms mass
#print axioms uniform
end Palette
end ConstrainedForest.FG
