import TradeTree
/-! A credited edge remains a bridge of its specified cut in the primary tree. Other extra connections do not cross it. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open BSet Planar Strata Kruskal Off FG Law
variable {I : Instance} {α : Type}

namespace Trades
variable {H : I.TrailSystem} {d : Table I.n} {M : Engine I} {L : Book I.n} {a : I.Cut → Bool}
    {j : Nat} {q r v w : Branch I.n} {S : Choice I} {s : I.Site} {W C F T : Rat}
    {A : Trades I α} {i k l : α} {m : Move I} {g : α → Option (Move I)}
    {e f : Edge I.Vertex} {X U V Y Z : I.Cut} {ρ : Rat}

open Sampled
variable [DecidableEq α] {G : Graph I.Vertex}

variable (t : H.Sampled d M L a W S) (c : Correct H d M L a S A)
    (hd : Law.Draw A.slots (fun i => Law.thin ρ (A.law i)) g) (b : Assembled H d M L a S A g G)
include c hd b

theorem saved_bridge (hi : i ∈ A.slots) (hq : q ∈ A.contest.saved g i) :
    FG.Bridge G (repEdge M S q) (A.sideAt i q) := by
  have hm := picked_protected c hd hi hq
  have hu : q ∈ A.removed g := List.mem_flatMap.mpr ⟨i,hi,hq⟩
  have hh := (saved_by hi hq).1
  refine ⟨b.stays _ ((c.toOrganization.erased g).incl _ hu) (c.toOrganization.untouched hu),
    straddles_eq.mp hm.cross,?_⟩
  intro e he hn
  rcases b.all _ he with ⟨ht,hf⟩|⟨k,hk,r,hr,rfl⟩
  · apply Classical.byContradiction
    intro hx
    obtain ⟨r,hr,h'⟩ := (hm.old _ ht (straddles_eq.mpr hx)).resolve_left hn
    exact hf (List.mem_map.mpr ⟨r,List.mem_flatMap.mpr ⟨i,hh,hr⟩,h'.symm⟩)
  by_cases heq : k=i
  · subst k
    exact hm.new _ (List.mem_map.mpr ⟨_,hr,rfl⟩)
  exact (saved_safe hi hq hk heq).2 _
    (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,hr,rfl⟩)))

omit b c hd in
theorem silent (hi : i ∈ A.slots) (hq : q ∈ A.contest.saved g i)
    (hk : k ∈ A.active g) (hn : k≠i) :
    Stable (A.pick g k).extra (A.sideAt i q) :=
  (saved_safe hi hq hk hn).2.subset (fun _ h' => List.mem_append.mpr (.inr h'))

omit b c hd in
theorem silent_all (hi : i ∈ A.slots) (hq : q ∈ A.contest.saved g i)
    (hx : Stable (A.pick g i).extra (A.sideAt i q)) :
    Stable (A.extras g) (A.sideAt i q) := by
  intro e he
  obtain ⟨k,hk,hm⟩ := List.mem_flatMap.mp he
  by_cases heq : k=i
  · subst k;exact hx _ hm
  exact silent hi hq hk heq _ hm

omit b c hd in
theorem silent_pair (hi : i ∈ A.slots) (hq : q ∈ A.contest.saved g i)
    (hr : r ∈ A.contest.saved g i)
    (hx : Stable (A.pick g i).extra (mixCut (A.sideAt i q) (A.sideAt i r))) :
    Stable (A.extras g) (mixCut (A.sideAt i q) (A.sideAt i r)) := by
  intro e he
  obtain ⟨k,hk,hm⟩ := List.mem_flatMap.mp he
  by_cases heq : k=i
  · subst k;exact hx _ hm
  rw [mixCut,mixCut,silent hi hq hk heq e hm,silent hi hr hk heq e hm]

end Trades
end ConstrainedForest.Instance.TrailSystem
