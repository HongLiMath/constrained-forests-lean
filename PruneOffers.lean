import BackupTotal
/-! A single scan drops redundant offers while keeping a private test for each retained one. -/
set_option autoImplicit false
namespace ConstrainedForest.ShortCover
variable {α β : Type} {X Y F : List α} {Q : List β} {e f : α} {q r : β} {p : β → α → Bool}


def needs (Q : List β) (p : β → α → Bool) (e : α) (Y : List α) :=
  Q.any fun q => p q e && !(Y.any (p q))
def scan (Q : List β) (p : β → α → Bool) (F : List α) : List α → List α
  | [] => []
  | e::X => if needs Q p e (F++X) then e::scan Q p (e::F) X else scan Q p F X
def choose (Q : List β) (p : β → α → Bool) (X : List α) := scan Q p [] X

theorem needs_iff : needs Q p e Y=true ↔
    ∃ q ∈ Q, p q e=true ∧ ∀ f ∈ Y, p q f=false := by
  simp [needs,List.any_eq_true]

theorem scan_sub : InSet X (scan Q p F X) := by
  induction X generalizing F with
  | nil => exact fun _ h => h
  | cons e X ih =>
    intro a ha
    rw [scan] at ha
    split at ha
    · exact List.mem_cons.mpr ((List.mem_cons.mp ha).imp_right (ih a))
    exact List.mem_cons_of_mem e (ih a ha)

theorem scan_hits (hq : q ∈ Q) (he : e ∈ X) (ht : p q e=true)
    (hf : ∀ u ∈ F, p q u=false) : ∃ f ∈ scan Q p F X, p q f=true := by
  induction X generalizing F e with
  | nil => contradiction
  | cons u X ih =>
    rw [scan]
    split
    · cases hu : p q u with
      | true => exact ⟨_,List.mem_cons_self,hu⟩
      | false =>
        have hx := (List.mem_cons.mp he).resolve_left fun h => by rw [h,hu] at ht;contradiction
        obtain ⟨f,hg,hh⟩ := ih (F:=u::F) hx ht (fun v hv =>
          (List.mem_cons.mp hv).elim (fun h => h.symm ▸ hu) (hf v))
        exact ⟨_,List.mem_cons_of_mem _ hg,hh⟩
    rename_i hn
    rcases List.mem_cons.mp he with rfl|he
    · by_cases hx : ∃ v ∈ X, p q v=true
      · obtain ⟨v,hv,hh⟩ := hx
        exact ih hv hh hf
      exact False.elim (hn (needs_iff.mpr ⟨q,hq,ht,fun v hv =>
        (List.mem_append.mp hv).elim (hf v)
          (fun h => Bool.eq_false_iff.mpr (fun hh => hx ⟨v,h,hh⟩))⟩))
    exact ih he ht hf
end ConstrainedForest.ShortCover
