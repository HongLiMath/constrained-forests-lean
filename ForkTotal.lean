import ForkPairs
/-! A positive ordinary charge forces two lower witnesses in distinct children. Their common ancestor is unique. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

open FG
namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

theorem paint_fork (hw : H.Drawn d M L a S X A Q) (hr : r ∈ H.ordList L a)
    (hs : sub r.top A) (hp : 0 < H.sourcePaint d M L a X r) :
    1 ≤ forkCount M S Q r := by
  have hl := t.ord_legal hr
  obtain ⟨B,hb⟩ := List.exists_mem_of_ne_nil r.kids (by
    intro he
    have := hl.many
    rw [he] at this
    contradiction)
  obtain ⟨U,hu,hd⟩ := hl.other hl.many hb
  obtain ⟨q,hq,hq'⟩ := t.costly_child h hw hr hs hp hu
  obtain ⟨v,hv,hv'⟩ := t.costly_child h hw hr hs hp hb
  have hx := hq' _ (t.rep_nodes (hw.owned _ hq).1).1
  have hz := hv' _ (t.rep_nodes (hw.owned _ hv).1).1
  have hn : q≠v := by
    rintro rfl
    exact hd (hl.separate _ hu _ hb _ hx hz)
  have hh : ∃ p ∈ cutPairs Q,
      r.owns (some (repEdge M S p.1).1) (some (repEdge M S p.2).1)=true := by
    rcases cutPairs_mem hq hv hn with he|he
    · exact ⟨_,he,hl.owns_of hu hb hd hx hz⟩
    · exact ⟨_,he,hl.owns_of hb hu (Ne.symm hd) hz hx⟩
  obtain ⟨p,he,ho⟩ := hh
  unfold forkCount
  apply Rat.le_trans _ (rs_ge (fun _ _ => ind_nonneg _) he)
  rw [ho,ind_true]
  exact Rat.le_refl

omit h in
theorem fork_total (A : I.Cut) (Q : Book I.n) :
    branchSum (H.sourceBook L a) A (forkCount M S Q) ≤ ((cutPairs Q).length:Rat) := by
  rw [branch_as]
  have hi' : InSet (H.sourceBook L a) (belowList (H.sourceBook L a) A) :=
    fun _ he => (belowList_iff.mp he).1
  apply Rat.le_trans (rs_included (show (belowList (H.sourceBook L a) A).Nodup from
    t.joined.unique.filter _) hi' (fun _ _ => fork_nn M S Q _))
  unfold forkCount
  rw [rs_swap]
  have hs := rs_mono (xs:=cutPairs Q) (fun p _ =>
    unique_debit t.joined (some (repEdge M S p.1).1) (some (repEdge M S p.2).1))
  rwa [rs_const,Rat.mul_one] at hs

end Sampled
end ConstrainedForest.Instance.TrailSystem
