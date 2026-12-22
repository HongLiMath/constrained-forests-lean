import GreenMember
/-! Concatenating all local edges or interleaving by subtree gives the same multiset. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
variable {α β : Type}

theorem weave (L : List α) (f g : α → List β) :
    (L.flatMap f ++ L.flatMap g).Perm (L.flatMap fun a => f a ++ g a) := by
  induction L with
  | nil => exact .refl _
  | cons a L ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc ]
    apply List.Perm.trans (List.Perm.append_right _ List.perm_append_comm)
    rw [List.append_assoc]
    exact List.Perm.append_left _ ih

theorem Tree.permute {V : List α} {T S : Graph α}
    (h : Tree V T) (hp : T.Perm S) : Tree V S :=
  ⟨h.unique,h.support.mono (fun _ hi => hp.mem_iff.mpr hi),
    h.connected.mono (fun _ hi => hp.mem_iff.mp hi),by rw [← hp.length_eq,h.size]⟩
end ConstrainedForest.FG
