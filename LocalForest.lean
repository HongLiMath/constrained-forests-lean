import GroupCounts
/-! The selected local forest contains exactly k − 1 − g distinct
allowed links. Ownership forbids a repeated link between different parts. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
structure LocalForest (Z : List (Position I)) (S : List (Link I)) : Prop where
  unique : S.Nodup
  uses : InSet (H.allowed d M q) S
  size : (S.length:Rat) + ((Z.length:Rat) + 1) = q.k
  connected : ∀ P ∈ leftover q.kids Z :: Z, Joins P (kidGraph P S)
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}

variable {Z : List (Position I)}
theorem same_part (hl : q.Legal) (ht : Grouping q.kids Z) (hp : P ∈ Z) (hq : Q ∈ Z)
    (he : e.localAt (q.restrictTo P) = true)
    (hf : e.localAt (q.restrictTo Q) = true) : P=Q := by
  have hd : (q.restrictTo P).Legal :=
    legal_of_owned (q:=q.restrictTo P) (hl.limit (ht.within _ hp)) he
  have hd' : (q.restrictTo Q).Legal :=
    legal_of_owned (q:=q.restrictTo Q) (hl.limit (ht.within _ hq)) hf
  obtain ⟨a,_,B,_,ha,_,hb,_,_,hx,_⟩ := hd.endpoints he
  obtain ⟨b,_,D,_,hb',_,hd'',_,_,hy,_⟩ := hd'.endpoints hf
  have h1 := Option.some.inj (ha.symm.trans hb')
  subst b
  have h2 := hl.separate _ ((ht.within _ hp).incl _ hb) _
    ((ht.within _ hq).incl _ hd'') a hx hy
  exact ht.separate _ hp _ hq B hb (h2.symm ▸ hd'')

theorem ReleasePlan.forest (r : H.ReleasePlan d M xs q Z) (hl : q.Legal) :
    H.LocalForest d M q Z (H.spliceForest d M q Z) := by
  have ht := r.partition hl
  have hh := fun P (hp : P ∈ leftover q.kids Z :: Z) => r.part_tree hl hp
  refine ⟨?_,?_,?_,?_⟩
  · exact nodup_flat ht.unique (fun _ hp => (hh _ hp).unique)
      (fun _ hp _ hq _ he hf => same_part hl ht hp hq
        ((hh _ hp).owned _ he) ((hh _ hq).owned _ hf))
  · intro i hi
    obtain ⟨A,ha,he⟩ := List.mem_flatMap.mp hi
    exact (hh A ha).used _ he
  · have hs := ht.forest_size (g:=H.partTree d M q) hl.unique (fun _ hp => (hh _ hp).size)
    rw [List.length_cons,Rat.natCast_add,Rat.natCast_ofNat] at hs
    exact hs
  · intro U hu
    apply (hh U hu).joins.add_edges
    intro a _ b _ he
    obtain ⟨ha,hb,hd,i,hi,h1,h2⟩ := kid_adj.mp he
    exact kid_adj.mpr ⟨ha,hb,hd,i,List.mem_flatMap.mpr ⟨_,hu,hi⟩,h1,h2⟩

theorem LocalForest.limit {S : List (Link I)} (hf : H.LocalForest d M q Z S) :
    (S.length:Rat)+1 ≤ q.k := by
  rw [← hf.size]
  exact (show ∀ a b : Rat, 0 ≤ b → a+1 ≤ a+(b+1) by intros; grind)
    _ _ Rat.natCast_nonneg
namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn

theorem local_forest (xs : List (Link I)) :
    H.LocalForest d M q (H.releases d M xs q N) (H.largeChoice d M xs q N) :=
  (h.release_plan hm hq hn xs).forest (h.coarse.member _ hq).2.1
end Placed
end ConstrainedForest.Instance.TrailSystem
