import RunPlan
/-! Properties of the induced merger on one part, also for singletons.
A local link witnesses the presence of two distinct children. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata BSet Kruskal Planar Off
variable {n : Nat} {q : Branch n} {x y : Node n}
theorem Strata.legal_of_owned (hd : Division q.top q.kids) (he : q.owns x y = true) :
    q.Legal := by
  obtain ⟨ht,hk⟩ := Bool.and_eq_true _ _ |>.mp he
  obtain ⟨hx,hy⟩ := Bool.and_eq_true _ _ |>.mp ht
  cases x with
  | none => contradiction
  | some a =>
    cases y with
    | none => contradiction
    | some b =>
      refine ⟨hd,hd.arity (x:=a) (y:=b) hx hy ?_⟩
      intro A ha hu hv
      have hh : q.kids.any (fun A => both A (some a) (some b)) = true :=
        List.any_eq_true.mpr ⟨A,ha,Bool.and_eq_true _ _ |>.mpr ⟨hu,hv⟩⟩
      simp [hh] at hk

theorem Strata.Branch.Legal.lift_part {L : List (Mask n)} (hl : q.Legal)
    (hs : Subfamily q.kids L) (he : (q.restrictTo L).owns x y = true) :
    q.owns x y = true := by
  have hd : Division (q.restrictTo L).top (q.restrictTo L).kids := hl.limit hs
  obtain ⟨a,b,A,C,hx,hy,ha,hc,hne,hu,hv⟩ := (legal_of_owned hd he).endpoints he
  rw [hx,hy]
  exact hl.owns_of (hs.incl _ ha) (hs.incl _ hc) hne hu hv

namespace Instance.TrailSystem
variable {I : Instance} {q : Branch I.n} {P : Position I} {es : List (Link I)}
theorem part_support (M : Engine I) (hd : Division q.top q.kids) (es : List (Link I)) :
    (ends M).supported q.top (es.filter fun e => e.localAt q) := by
  intro e he
  have ht := (List.mem_filter.mp he).2
  have hl : q.Legal := legal_of_owned hd ht
  obtain ⟨_,_,ha,hb,_⟩ := end_info M hl ht
  exact ⟨ha,hb⟩

theorem induced_kids (hj : FG.Joins P (kidGraph q.kids es)) :
    FG.Joins P (kidGraph P es) := by
  apply hj.add_edges
  intro A ha C hc he
  exact kid_adj.mpr ⟨ha,hc,(kid_adj.mp he).2.2⟩
end Instance.TrailSystem
end ConstrainedForest
