import StrandTiles
/-! Summing coverage and block size bounds over disjoint chains. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α : Type} {Z : List (List α)} {S : List (List (List α))}
    {g : List (List α) → List (List α)} {l : Nat}

theorem pair_limit (h : ∀ P ∈ Z, P.length ≤ 2) : Z.flatten.length ≤ 2*Z.length := by
  induction Z with
  | nil => simp
  | cons P Z ih =>
    have hp := h P (by simp)
    have ht := ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    rw [List.flatten_cons,List.length_append,List.length_cons]
    omega

theorem chain_total (h : ∀ W ∈ S, l*(g W).length ≤ (g W).flatten.length ∧
    2*W.length ≤ (g W).flatten.length+8*(l+10)) :
    l*(S.flatMap g).length ≤ (S.flatMap g).flatten.length ∧
    2*S.flatten.length ≤ (S.flatMap g).flatten.length+8*(l+10)*S.length := by
  induction S with
  | nil => simp
  | cons W S ih =>
    obtain ⟨ha,hb⟩ := h W (by simp)
    obtain ⟨hc,hd⟩ := ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    rw [List.flatMap_cons,List.flatten_append,List.flatten_cons,List.length_cons,
        List.length_append,List.length_append,List.length_append,Nat.mul_add,Nat.mul_succ]
    constructor <;> omega

theorem gaps_accounted [DecidableEq α] {V U : List α} (hd : V.Nodup) (hu : Subfamily V U) :
    FG.missing V U + (U.length:Rat) = (V.length:Rat) := by
  rw [FG.missing,FG.count_card,← Rat.natCast_add]
  exact congrArg Nat.cast (remove_length hd hu)

theorem left_accounted [DecidableEq α] {V : List α} (hd : V.Nodup) (hz : Pieces V Z) :
    (leftover V Z).length+Z.flatten.length = V.length := remove_length hd hz.flat
end ConstrainedForest
