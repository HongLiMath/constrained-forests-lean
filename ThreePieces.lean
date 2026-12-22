import FindPivot
/-! The singleton pivot and its two separated sides form a partition. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

variable [DecidableEq α]
theorem Separation.pivot_group (p : Separation (without S x) G U W) (hd : S.Nodup)
    (hx : x ∈ S) : Grouping S [[x],U,W] := by
  have hs := without_sub hd x
  have hg := split_groups p.left.unique p.right.unique p.a p.b p.wholeSet.incl p.covers
    (fun a ha hb => (List.nodup_append.mp p.wholeSet.unique).2.2 a ha a hb rfl)
  have hp : Pieces S [[x],U,W] := by
    apply (hg.pieces.enlarge hs).prepend ⟨by simp,one_in hx⟩ ⟨x,by simp⟩
    intro a ha hb
    have ht : a ∈ U++W := by simpa using hb
    exact (mem_without.mp (p.wholeSet.incl _ ht)).2 (List.mem_singleton.mp ha)
  refine ⟨hp.unique,hp.nonempty,hp.within,?_,hp.separate⟩
  intro a ha
  by_cases he : a=x
  · exact ⟨[x],by simp,List.mem_singleton.mpr he⟩
  · rcases List.mem_append.mp (p.covers _ (mem_without.mpr ⟨ha,he⟩)) with hu|hw
    · exact ⟨U,by simp,hu⟩
    · exact ⟨W,by simp,hw⟩

theorem Sparse.weight_bound (s : Sparse V h w G t) (ht : rs V (fun a => h a-2) ≤ t) :
    weight h w G V ≤ 2+3*t := by
  have h1 := s.omitted
  have h2 := s.top
  unfold weight
  grind
end ConstrainedForest.Cuts
