import OrdinaryPaint
/-! Bound all contributions of a subtree by the terminal cut inside the block. Unowned edges require no assumption. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

variable {p l : Node I.n}
theorem subcut_bound (hl : Joined (H.coarseBott d) H.P (H.sourceBook L a) (localEdges M S))
    (A U : I.Cut) (p l : Node I.n) :
    branchSum (H.sourceBook L a) A
        (fun r => ind (r.owns p l && (up U p != up U l))) ≤ ind (hitInside A U p l) := by
  unfold branchSum
  by_cases he : ∃ r ∈ H.sourceBook L a, sub r.top A ∧ r.owns p l=true
  · obtain ⟨r,hr,hs,ho⟩ := he
    rw [rs_single hl.unique hr]
    · have ht := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ho).1
      simp only [if_pos (covered_iff.mpr hs),ho,hitInside,Strata.both,up_sub hs _ ht.1,up_sub hs _ ht.2]
      exact Rat.le_refl
    intro q hq hn
    have hz : q.owns p l=false := Bool.eq_false_iff.mpr fun hv =>
      hn (hl.unique_owner hq hr hv ho)
    simp [hz]
  · apply Rat.le_trans _ (ind_nonneg _)
    apply (show ∀ z : Rat, z=0 → z ≤ 0 by intros;grind)
    apply rs_eq_zero
    intro q hq
    split
    · rename_i hv
      have hz : q.owns p l=false := Bool.eq_false_iff.mpr fun ho =>
        he ⟨_,hq,covered_iff.mp hv,ho⟩
      simp [hz]
    · rfl
end ConstrainedForest.Instance.TrailSystem
