import FundedShapes
/-! Recover the remaining law with the external zero-one LP algorithm and verify every possible draw. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n)

variable {H d M q} {r : Branch I.n} {A B C : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {L : Book I.n} {U V : Position I}
    {G T : FG.Graph I.Cut} {v : FG.Edge I.Cut} {t p j w : Rat}
    {g : FG.Edge I.Cut → Link I} {xs : List (Link I)}
open Cuts Allocation
variable {b η : Rat} {K : Nat} {N : Decomposer (Link I)} {l : Request I} {x : Draw I}

namespace Funded
variable (u : H.Funded d M q G t p w) (hn : ConvexRecovery N)
include u hn

theorem recovered :
    let m := H.leftLaw d M q G p N
    (ends M).Packed q.top q.classes (H.localList d M q) (H.unreserved d M q G p) m ∧
      ExactMargins (H.localList d M q) (H.unreserved d M q G p) m :=
  u.vector.decompose hn (H.local_support d M u.supply.legal) u.supply.legal.nonempty

theorem mixture : Mixture (requests q G) p (H.asked d M q G)
    ((H.leftLaw d M q G p N).push Draw.plain) :=
  ⟨u.reserve.price,fun _ _ => (Law.valid_realize _ _ _).push _,u.reserve.left,
    (u.recovered hn).1.valid.push _⟩
theorem sample (hx : (H.labelled d M q G p N).Occurs x) :
    x.possible H d M q ∧ (x.full.length:Rat)+1=q.k := by
  rcases mix_cases hx with ⟨l,hl,i,hi,rfl⟩|⟨i,hi,rfl⟩
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hp,hz⟩ := u.allowed l hl
    refine ⟨u.supply.figure_possible hp hj hz,?_⟩
    change ((markDraw l.1 l.2 j.val).full.length:Rat)+1=q.k
    rw [mark_full]
    exact u.supply.figure_size hp hj
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have ht := (u.recovered hn).1.trees _ hj
    have hl := u.supply.legal
    exact ⟨⟨ht.2.1,graph_joins hl (fun _ he => (List.mem_filter.mp (ht.2.1 _ he)).2)
      ht.2.2.2.1,fun hv => by contradiction⟩,ht.2.2.2.2.trans hl.rank_eq⟩

end Funded
end ConstrainedForest.Instance.TrailSystem
