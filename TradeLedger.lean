import TradeCertificates
/-! The old representatives replaced by active moves and those removed at a profit are two disjoint lists without repetitions. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open BSet Planar Strata Kruskal Off FG Law
variable {I : Instance} {α : Type}

namespace Trades
variable {H : I.TrailSystem} {d : Table I.n} {M : Engine I} {L : Book I.n} {a : I.Cut → Bool}
    {j : Nat} {q r v w : Branch I.n} {S : Choice I} {s : I.Site} {W C F T : Rat}
    {A : Trades I α} {i k l : α} {m : Move I} {g : α → Option (Move I)}
    {e f : Edge I.Vertex} {X U V Y Z : I.Cut} {ρ : Rat}

variable [DecidableEq α]
namespace Organization
variable (c : Organization H L a A)
include c
theorem rotated (g : α → Option (Move I)) : Subfamily (H.ordList L a) (A.changed g) := by
  refine ⟨nodup_flat (c.distinct.filter _) (fun _ hi =>
    (c.groups _ (active_in hi)).unique) ?_,?_⟩
  · exact fun _ hi _ hk _ hq hr => active_unique hi hk hq hr
  intro q hq
  obtain ⟨i,hi,hh⟩ := List.mem_flatMap.mp hq
  exact (c.groups i (active_in hi)).incl _ hh

theorem erased (g : α → Option (Move I)) : Subfamily (H.ordList L a) (A.removed g) := by
  refine ⟨nodup_flat c.distinct (fun i hi => ((c.demands i hi).unique.filter _)) ?_,?_⟩
  · intro i hi k hk q hq hr
    obtain ⟨ha,hm⟩ := saved_by hi hq
    obtain ⟨hb,hn⟩ := saved_by hk hr
    obtain ⟨r,hu,hv⟩ := clash_iff.mp (c.together i hi k hk _ hm hn)
    exact active_unique ha hb hu hv
  intro q hq
  obtain ⟨i,hi,hh⟩ := List.mem_flatMap.mp hq
  exact (c.demands i hi).incl _ (saved_by hi hh).2

theorem untouched (hq : q ∈ A.removed g) : q ∉ A.changed g := by
  obtain ⟨i,hi,hq⟩ := List.mem_flatMap.mp hq
  intro hr
  obtain ⟨k,hk,hk'⟩ := List.mem_flatMap.mp hr
  by_cases he : k=i
  · subst k;exact c.separate _ hi _ (saved_by hi hq).2 hk'
  exact (saved_safe hi hq hk he).1 hk'

theorem all_old (g : α → Option (Move I)) : Subfamily (H.ordList L a) (A.eraseList g) := by
  refine ⟨List.pairwise_append.mpr ⟨(c.rotated g).unique,(c.erased g).unique,?_⟩,?_⟩
  · intro q hq r hr he
    exact c.untouched hr (he ▸ hq)
  intro q hq
  exact (List.mem_append.mp hq).elim ((c.rotated g).incl _) ((c.erased g).incl _)
end Organization

end Trades
end ConstrainedForest.Instance.TrailSystem
