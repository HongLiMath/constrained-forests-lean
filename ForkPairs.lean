import OffOwnerTotal
/-! Count potential branching sources by unordered pairs of cut edges, preserving list multiplicities. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

def cutPairs {n : Nat} : Book n → List (Branch n × Branch n)
  | [] => []
  | q::Q => Q.map (Prod.mk q) ++ cutPairs Q
def forkCount (Q : Book I.n) (r : Branch I.n) :=
  rs (cutPairs Q) (fun p =>
    ind (r.owns (some (repEdge M S p.1).1) (some (repEdge M S p.2).1)))

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

theorem cutPairs_mem (hq : q ∈ Q) (hv : v ∈ Q) (hn : q≠v) :
    (q,v) ∈ cutPairs Q ∨ (v,q) ∈ cutPairs Q := by
  induction Q with
  | nil => contradiction
  | cons r Q ih =>
    rw [cutPairs]
    rcases List.mem_cons.mp hq with he|hq' <;> rcases List.mem_cons.mp hv with hf|hv'
    · exact False.elim (hn (he.trans hf.symm))
    · subst r;exact .inl (List.mem_append_left _ (List.mem_map.mpr ⟨_,hv',rfl⟩))
    · subst r;exact .inr (List.mem_append_left _ (List.mem_map.mpr ⟨_,hq',rfl⟩))
    · exact (ih hq' hv').imp (List.mem_append_right _) (List.mem_append_right _)

theorem cutPairs_count (hn : Q.length ≤ 3) : (cutPairs Q).length ≤ 3 := by
  cases Q with
  | nil => simp [cutPairs]
  | cons _ Q =>
    cases Q with
    | nil => simp [cutPairs]
    | cons _ Q =>
      cases Q with
      | nil => simp [cutPairs]
      | cons _ Q =>
        have hz : Q=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hn;omega)
        subst Q
        simp [cutPairs]

theorem fork_nn (M : Engine I) (S : Choice I) (Q : Book I.n) (r : Branch I.n) :
    0 ≤ forkCount M S Q r := rs_nonneg (fun _ _ => ind_nonneg _)

theorem unique_debit {n : Nat} {tip : Planar.Mask n → Prop} {rule : Branch n → Prop}
    {P : Planar.Mask n} {D : Book n} (hl : Layout tip rule P D) (x z : Node n) :
    rs D (fun r => ind (r.owns x z)) ≤ 1 := by
  by_cases he : ∃ r ∈ D, r.owns x z=true
  · obtain ⟨r,hr,ho⟩ := he
    rw [rs_single hl.unique hr]
    · exact ind_le _
    intro v hv hn
    have hh : v.owns x z=false := Bool.eq_false_iff.mpr fun hg =>
      hn (hl.unique_owner hv hr hg ho)
    rw [hh,ind_false]
  · rw [rs_eq_zero (fun q hq => by
      have hh : q.owns x z=false := Bool.eq_false_iff.mpr fun hh => he ⟨_,hq,hh⟩
      rw [hh,ind_false])]
    decide
end ConstrainedForest.Instance.TrailSystem
