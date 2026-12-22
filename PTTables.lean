import PTGroupBits
import PTState
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! The two dynamic programs have different row invariants. A preorder table draws every record from the input book. A frontier stores at most n+1 masks per row. -/
open Strata Planar
variable {n : Nat}

noncomputable abbrev kBranch := Shape.ConstrainedForest.Strata.Branch
noncomputable abbrev kBook (X : Scope) (n : X.dom → Nat) := (kBranch X n).seq
noncomputable abbrev kTree (X : Scope) (n : X.dom → Nat) := ((kMask X n).pair (kBook X n)).seq
noncomputable abbrev kFront (X : Scope) (n : X.dom → Nat) := ((kMask X n).pair (kMask X n).seq).seq

def nextTree (D : Book n) (E : TreeTable n) := D.map (makeEntry D.length E)
def nextTable (keep : Mask n → Bool) (D : Book n) (E : FrontTable n) := D.map (nextFront keep E)
pt_derive nextTree
pt_derive nextTable

theorem treeRows (D : Book n) (k : Nat) :
    (traversal D k).length ≤ D.length ∧
      ∀ u ∈ traversal D k, True ∧ u.2.length ≤ D.length ∧ ∀ q ∈ u.2, q ∈ D := by
  induction k with
  | zero => simp [traversal]
  | succ k ih =>
    rw [traversal]
    refine ⟨by simp,?_⟩
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    refine ⟨trivial,List.length_take_le ..,?_⟩
    intro r hr
    rcases List.mem_cons.mp (List.mem_of_mem_take hr) with rfl|hu
    · exact hq
    obtain ⟨A,_,ha⟩ := List.mem_flatMap.mp hu
    unfold readTree at ha
    split at ha
    next u e => exact (ih.2 u (List.mem_of_find?_eq_some e)).2.2 r ha
    contradiction

theorem frontRows (keep : Mask n → Bool) (D : Book n) (k : Nat) :
    (stages keep D k).length ≤ D.length ∧
      ∀ u ∈ stages keep D k, True ∧ u.2.length ≤ n+1 ∧ ∀ _q ∈ u.2, True := by
  cases k with
  | zero => simp [stages]
  | succ k =>
    rw [stages]
    refine ⟨by simp,?_⟩
    intro z hz
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hz
    refine ⟨trivial,?_,by simp⟩
    simp [nextFront]
    split
    · simp
    exact Nat.le.step (List.length_take_le ..)

theorem treeCost (X : Scope) (n : X.dom → Nat) (hn : WI X n) (D : ∀ i, Book (n i))
    (h : Ok (kBook X n) D) (k : X.dom → Nat) (hk : WI X k) :
    Ok (kTree X n) (fun i => traversal (D i) (k i)) := by
  have hl := Limited.of_read h.length
  have hr := FitsOn.mem (Storage.ConstrainedForest.Strata.Branch X n hn) h
  have hs := (((Fits.mask hn).on.pair (hr.seq hl)).seq hl)
  refine hs.iterate (fun i => traversal (D i)) hk (fun i j _ => treeRows (D i) j)
    (Ok.nil _) ?_
  intro Y f j _ _ hj
  have ht : Ok ((kTree X n).pre f) (fun i => nextTree (D (f i)) (traversal (D (f i)) (j i))) :=
    Rules.ConstrainedForest.PT.nextTree Y _ (hn.pull f) _ (h.weaken f) _ hj
  exact ht.congr fun i => by simp only [traversal,nextTree]

theorem frontCost (X : Scope) (n : X.dom → Nat) (hn : WI X n)
    (keep : ∀ i, Mask (n i) → Bool) (hu : Ok ((kMask X n).arr (kBool X)) keep)
    (D : ∀ i, Book (n i)) (h : Ok (kBook X n) D) (k : X.dom → Nat) (hk : WI X k) :
    Ok (kFront X n) (fun i => stages (keep i) (D i) (k i)) := by
  have hm := (Fits.mask hn).on
  have hs := (hm.pair (hm.seq ((Limited.of_read hn).add (.const X 1)))).seq (.of_read h.length)
  refine hs.iterate (fun i => stages (keep i) (D i)) hk (fun i j _ => frontRows _ _ j)
    (Ok.nil _) ?_
  intro Y f j _ _ hj
  have ht : Ok ((kFront X n).pre f) (fun i =>
      nextTable (keep (f i)) (D (f i)) (stages (keep (f i)) (D (f i)) (j i))) :=
    Rules.ConstrainedForest.PT.nextTable Y _ (hn.pull f) (fun i => keep (f i))
      (hu.weaken f) _ (h.weaken f) _ hj
  exact ht.congr fun i => by simp only [stages,nextTable]

abbrev Rules.ConstrainedForest.Strata.traversal := treeCost
abbrev Rules.ConstrainedForest.Strata.stages := frontCost
pt_derive Strata.rebuild
end ConstrainedForest.PT
