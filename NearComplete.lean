import NearSearch
/-! No prefix of an admissible cut is lost. The list length at every
stage, including deduplication after each binary branching, is quadratic. -/
set_option autoImplicit false
namespace ConstrainedForest.Near
open Planar Off BSet
variable {n : Nat} {P X Y : Mask n} {G : Graph n} {C : CutSolver (Node n)} {a : Fin n}
    (hg : Suitable P G) (hc : MinSource C)
include hg hc
theorem stored (hy : NearCut P G Y) (ha : Y a = true) (is : List (Fin n)) :
    ∃ X ∈ stage P G C a is, ∀ i ∈ is, X i = Y i := by
  induction is with
  | nil =>
    obtain ⟨X,hx,_⟩ := offer hg hc hy ha (L:=[]) (by simp)
    exact ⟨X,hx,by simp⟩
  | cons i is ih =>
    obtain ⟨X,hx,hh⟩ := ih
    let t := is.map fun j => (j,X j)
    have ht : ∀ p ∈ (i,Y i)::t, Y p.1 = p.2 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · rfl
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
      exact (hh j hj).symm
    obtain ⟨Z,hz,he⟩ := offer hg hc hy ha ht
    refine ⟨Z,?_,?_⟩
    · rw [stage,in_uniq,List.mem_flatMap]
      refine ⟨X,hx,List.mem_append.mpr ?_⟩
      cases hyi : Y i with
      | false => left; rw [hyi] at hz; exact hz
      | true => right; rw [hyi] at hz; exact hz
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact he _ (List.mem_cons_self ..)
      exact (he _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,hj,rfl⟩))).trans (hh j hj)

theorem listed : X ∈ enumerate P G C ↔ NearCut P G X := by
  rw [enumerate,in_uniq,List.mem_flatMap]
  constructor
  · exact fun ⟨_,_,h⟩ => staged h
  · intro hx
    obtain ⟨a,ha⟩ := hx.2.1
    obtain ⟨Y,hy,he⟩ := stored hg hc hx ha (List.finRange n)
    have hh : Y = X := funext fun i => he i (mem_all i)
    exact ⟨a,mem_all a,hh ▸ hy⟩

theorem Suitable.polygons (hb : BenczurGoemans) (hn : ∃ i, P i = true) :
    Tree P (enumerate P G C) ∧ (enumerate P G C).length ≤ (n+1)^2 :=
  hg.project hb hn (uniq_nodup _) (fun _ h => (listed hg hc).mp h)

omit hc in
theorem stage_bound (hb : BenczurGoemans) (hn : ∃ i, P i = true)
    (C : CutSolver (Node n)) (a : Fin n) (is : List (Fin n)) :
    (stage P G C a is).length ≤ (n+1)^2 :=
  (hg.project hb hn (no_repeats is) (fun _ h => staged h)).2
end ConstrainedForest.Near
