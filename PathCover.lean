import PathRemoval
/-! Deterministic decomposition into disjoint paths, with a global
bound by the number of original entry vertices. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
variable {α : Type} [DecidableEq α] (V : List α) (T : Graph α)
def partitionPaths : Nat → List α → List (List α)
  | 0,_ => []
  | k+1,U =>
    match starts V T U with
    | [] => []
    | a::_ =>
      let P := followFrom T U.length U a
      P :: partitionPaths k (removePath U P)
def chains (U : List α) := partitionPaths V T U.length U

structure PathCover (U : List α) (L : List (List α)) : Prop extends Grouping U L where
  follows_edges : ∀ P ∈ L, follows T P = true
  bound : L.length ≤ (starts V T U).length

variable {V T} {U : List α} {k : Nat} {z : α}

theorem empty_paths (V : List α) (T : Graph α) : PathCover V T [] [] :=
  ⟨⟨by simp,by simp,by simp,by simp,by simp⟩,by simp,Nat.zero_le _⟩

theorem Tree.partition_spec (t : Tree V T) (hz : z ∈ V)
    (hu : Subfamily V U) (hn : z ∉ U)
    (hd : ∀ a ∈ U, degree T a=2) (hk : U.length ≤ k) :
    PathCover V T U (partitionPaths V T k U) := by
  induction k generalizing U with
  | zero =>
    have he : U = [] := List.length_eq_zero_iff.mp (by omega)
    rw [he]; exact empty_paths _ _
  | succ k ih =>
    rw [partitionPaths]
    cases he : starts V T U with
    | nil =>
      have he' : U = [] := by
        apply Classical.byContradiction
        intro hne
        obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil U hne
        exact t.start_exists hu.incl hz hn ha he
      rw [he']; exact empty_paths _ _
    | cons a L =>
      let P := followFrom T U.length U a
      have ha : a ∈ starts V T U := by rw [he]; exact List.mem_cons_self
      obtain ⟨_,hm,b,_,hab,hb⟩ := start_iff.mp ha
      have hp : Segment T U a P := follow_spec hu.unique hm hb hab hd (Nat.le_refl _)
      have hs := remove_shorter hu.unique hm hp.visited
      have hf := ih (hu.trans (remove_sub hu.unique P))
        (fun h => hn (mem_removePath.mp h).1)
        (fun _ hi => hd _ (mem_removePath.mp hi).1) (by omega)
      refine ⟨prepend_path hu.unique hp.simple hp.visited hf.toGrouping,?_,?_⟩
      · intro Q hq
        rcases List.mem_cons.mp hq with rfl|he'
        · exact hp.walk
        · exact hf.follows_edges _ he'
      · exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hf.bound (hp.fewer t.unique ha))

theorem Tree.chains_spec (t : Tree V T) (hz : z ∈ V)
    (hu : Subfamily V U) (hn : z ∉ U) (hd : ∀ a ∈ U, degree T a=2) :
    PathCover V T U (chains V T U) := t.partition_spec hz hu hn hd (Nat.le_refl _)
end ConstrainedForest.FG
