import JoinCenters
/-! A dominating set of at most four vertices extends to a connected one of at most ten. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V U W C R : List α} {G T : Graph α}
    {a b c d e w x y z : α} {k : Nat}

theorem join_all (hv : Joins V G) (hu : Dominating V G U) (hi : InSet V U)
    (hc : InSet V C) (hj : Joins C G) (hx : x ∈ C)
    (hr : ∀ a ∈ U, a ∈ C ∨ a ∈ R) (hs : Subfamily U R) (hk : R.length ≤ k) :
    ∃ W, InSet V W ∧ InSet W U ∧ Joins W G ∧ W.length ≤ C.length+3*k := by
  induction k generalizing R C with
  | zero | succ k ih =>
    by_cases he : R=[]
    · exact ⟨C,hc,fun a ha => (hr a ha).resolve_right (by simp [he]),hj,Nat.le_add_right ..⟩
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil R he
    first
    | have := List.length_pos_of_mem hy; omega
    | obtain ⟨b,hb,A,ha⟩ := reach_center hv hu hi hc hj hx hr hy hs.incl
      have ht : ∀ a ∈ U, a ∈ A ∨ a ∈ without R b := by
        intro a h
        by_cases hn : a=b
        · exact .inl (hn.symm ▸ ha.new)
        exact (hr _ h).imp (ha.keeps _) (fun h' => mem_without.mpr ⟨h',hn⟩)
      have hn := without_shorter hs.unique hb
      obtain ⟨W,hW,h1,h2,hl⟩ := ih ha.inside ha.joined (ha.keeps _ hx) ht
        (hs.trans (without_sub hs.unique b)) (by omega)
      have := ha.size
      exact ⟨W,hW,h1,h2,by omega⟩

theorem clean_subset (hd : V.Nodup) (hc : InSet V C) :
    ∃ W, Subfamily V W ∧ InSet W C ∧ InSet C W ∧ W.length ≤ C.length := by
  let W := V.filter fun x => decide (x ∈ C)
  have hx : Subfamily V W := Subfamily.filtered hd _
  have hs : InSet C W := fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2
  exact ⟨W,hx,fun _ ha => List.mem_filter.mpr ⟨hc _ ha,decide_eq_true ha⟩,hs,
    length_included hx.unique hs⟩

theorem Dominating.join (h : Dominating V G U) (hv : Joins V G) (hd : V.Nodup)
    (hu : Subfamily V U) (hm : U.length ≤ 4) (hx : x ∈ V) :
    ∃ C, Subfamily V C ∧ InSet C U ∧ Joins C G ∧ C.length ≤ 10 := by
  cases U with
  | nil =>
    obtain ⟨_,hb,_⟩ := h x hx (by simp)
    contradiction
  | cons a U =>
    have hc : InSet V [a] := by
      intro b hb
      rw [List.mem_singleton.mp hb]
      exact hu.incl _ List.mem_cons_self
    have hr : Subfamily (a::U) U :=
      ⟨(List.nodup_cons.mp hu.unique).2,fun _ hh => List.mem_cons_of_mem _ hh⟩
    have ht : ∀ b ∈ a::U, b ∈ [a] ∨ b ∈ U := by simp
    obtain ⟨W,hw,hi,hj,hl⟩ := join_all hv h hu.incl hc (single_joins a G)
      (by simp : a ∈ [a]) ht hr (k:=3) (by simp at hm; omega)
    obtain ⟨C,hc,h1,h2,h3⟩ := clean_subset hd hw
    exact ⟨C,hc,fun _ ha => h1 _ (hi _ ha),hj.same_nodes h2 h1,Nat.le_trans h3 hl⟩
end ConstrainedForest.FG
