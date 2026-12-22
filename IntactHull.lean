import PeelBlock
/-! Any nontrivial intact subgraph extends to a whole block with a single attachment for each discarded part. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V U W C R : List α} {G T : Graph α}
    {a b c d e w x y z : α} {k : Nat}

omit [DecidableEq α] in
theorem strict_size (hi : Subfamily V U) (ha : a ∈ V) (hx : a ∉ U) : U.length < V.length := by
  have hn : (a::U).Nodup := List.nodup_cons.mpr ⟨hx,hi.unique⟩
  have ht : InSet V (a::U) := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl|he
    · exact ha
    · exact hi.incl _ he
  exact length_included hn ht

omit [DecidableEq α] in
theorem break_join (h : ¬Joins V G) : ∃ X, Coherent V G X ∧ ¬Constant V X := by
  exact Classical.byContradiction fun he => h fun X hx =>
    Classical.byContradiction fun hh => he ⟨X,hx,hh⟩

theorem smaller_side (hd : V.Nodup) (hw : w ∈ V) (hn : ¬Joins (without V w) G)
    (hi : Subfamily V U) (hu : Intact U G) (hm : 2 ≤ U.length) :
    ∃ C f, Projection V G C f ∧ Subfamily C U ∧ C.length < V.length := by
  obtain ⟨a,ha,hne⟩ := fresh_from (U:=[w]) hu.unique (by simp; omega)
  obtain ⟨X,hx,hz⟩ := break_join hn
  have hp := side_projection hd hw hx (X a)
  refine ⟨_,_,hp,hu.keep_side hi hx ha (fun he => hne (by simp [he])),?_⟩
  have ht : ∃ x ∈ V, x ∉ oneSide V w X (X a) := by
    apply Classical.byContradiction
    intro he
    have hh : ∀ c ∈ without V w, X c = X a := by
      intro c hc
      obtain ⟨hcv,hcw⟩ := mem_without.mp hc
      exact Classical.byContradiction fun hf =>
        he ⟨c,hcv,fun hy => hf ((side_iff.mp hy).2.resolve_left hcw)⟩
    exact hz (fun _ h1 _ h2 => (hh _ h1).trans (hh _ h2).symm)
  obtain ⟨x,hv,he⟩ := ht
  exact strict_size hp.inside hv he

theorem Intact.hull (h : Intact U G) (hm : 2 ≤ U.length)
    (hi : Subfamily V U) (hd : V.Nodup) (hj : Joins V G) :
    ∃ C f, Projection V G C f ∧ Subfamily C U ∧ Intact C G := by
  suffices ∀ k, V.length ≤ k → ∃ C f, Projection V G C f ∧ Subfamily C U ∧ Intact C G from
    this V.length (Nat.le_refl _)
  intro k
  induction k generalizing V with
  | zero => intro hk; have := hi.size; omega
  | succ k ih =>
    intro hk
    by_cases he : ∃ w ∈ V, ¬ Joins (without V w) G
    · obtain ⟨w,hw,hn⟩ := he
      obtain ⟨W,g,hg,hu,hl⟩ := smaller_side hd hw hn hi h hm
      obtain ⟨C,f,hf,hs,ht⟩ := ih hu hg.inside.unique (hg.joins hj) (by omega)
      exact ⟨C,_,hg.compose hf,hs,ht⟩
    · exact ⟨V,id,Projection.self hd _,hi,hd,hj,fun x hx =>
        Classical.byContradiction fun hn => he ⟨x,hx,hn⟩⟩
end ConstrainedForest.FG
