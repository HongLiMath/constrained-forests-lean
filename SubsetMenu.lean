import PairCuts
/-! Subset enumeration on a fixed arity bound. Only the input order is retained. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

def choices : List α → List (List α)
  | [] => [[]]
  | x::V =>
    let Y := choices V
    Y ++ Y.map (fun S => x::S)

theorem choices_size (V : List α) : (choices V).length=2^V.length := by
  induction V with
  | nil => rfl
  | cons a V ih =>
    simp only [choices,List.length_cons,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

theorem filter_chosen (V : List α) (p : α → Bool) : V.filter p ∈ choices V := by
  induction V with
  | nil => simp [choices]
  | cons a V ih =>
    rw [choices,List.filter_cons]
    split
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))
    · exact List.mem_append.mpr (.inl ih)
theorem all_chosen (V : List α) : V ∈ choices V := by
  have h := filter_chosen V (fun _ => true)
  rwa [List.filter_eq_self.mpr (fun _ _ => rfl)] at h
theorem chosen_sub (hd : V.Nodup) (hs : S ∈ choices V) : Subfamily V S := by
  induction V generalizing S with
  | nil =>
    simp [choices] at hs
    subst S
    exact ⟨hd,whole _⟩
  | cons a V ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    rw [choices] at hs
    rcases List.mem_append.mp hs with he|he
    · exact ⟨(ih ht he).unique,fun _ hx => List.mem_cons_of_mem _ ((ih ht he).incl _ hx)⟩
    · obtain ⟨W,hw,rfl⟩ := List.mem_map.mp he
      have hh := ih ht hw
      exact ⟨List.nodup_cons.mpr ⟨fun hy => hn (hh.incl _ hy),hh.unique⟩,
        more_in List.mem_cons_self (fun _ hy => List.mem_cons_of_mem _ (hh.incl _ hy))⟩

theorem ordered_copy [DecidableEq α] (hd : V.Nodup) (hu : Subfamily V U) :
    ∃ W ∈ choices V, (∀ a, a ∈ U ↔ a ∈ W) ∧ U.length=W.length := by
  let p := fun a => decide (a ∈ U)
  have hh : ∀ a, a ∈ U ↔ a ∈ V.filter p := by
    intro a
    simp only [List.mem_filter,p,decide_eq_true_iff]
    exact ⟨fun ha => ⟨hu.incl _ ha,ha⟩,And.right⟩
  exact ⟨_,filter_chosen V p,hh,Nat.le_antisymm (length_included hu.unique
    (fun a => (hh a).mp)) (length_included (hd.sublist List.filter_sublist) (fun a => (hh a).mpr))⟩
end ConstrainedForest.Cuts
