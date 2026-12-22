import PTTrimming
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! The near-cut search stores the current suffix and at most (n+1)^2 completions. No validity assumptions are needed for this resource bound. -/
open Near Off Planar BSet
noncomputable abbrev kNode (X : Scope) (n : X.dom → Nat) := (kFin X n).opt
noncomputable abbrev kLegs {X : Scope} {A : X.dom → Type} (K : Kind X A) :=
  (Shape.ConstrainedForest.Leg X A K).seq
noncomputable abbrev kSolver {X : Scope} {A : X.dom → Type} (K : Kind X A) :=
  (kLegs K).arr ((K.pair (kBool X)).seq.arr (K.arr (kBool X)))
noncomputable abbrev kCandidates (X : Scope) (n : X.dom → Nat) :=
  (kFin X n).seq.pair (kMask X n).seq

pt_derive Near.initial
pt_derive Near.push

theorem candidates_bound {n : Nat} (P : Mask n) (G : Near.Graph n) (C : CutSolver (Node n))
    (a : Fin n) (v : List (Fin n)) :
    (Near.table P G C a v).1 = v ∧ (Near.table P G C a v).2.length ≤ (n+1)^2 := by
  induction v with
  | nil =>
    refine ⟨rfl,?_⟩
    change (propose P G C a []).length ≤ (n+1)^2
    unfold propose
    dsimp only
    split
    · exact Nat.pow_pos (Nat.succ_pos _) 
    exact Nat.zero_le _
  | cons x v ih =>
    change (Near.push P G C a x (Near.table P G C a v)).1 = _ ∧
      (Near.push P G C a x (Near.table P G C a v)).2.length ≤ _
    exact ⟨congrArg (x::·) ih.1,List.length_take_le ..⟩

theorem nearCost (X : Scope) (n : X.dom → Nat) (hn : WI X n)
    (P : ∀ i, Mask (n i)) (hp : Ok (kMask X n) P)
    (G : ∀ i, Near.Graph (n i)) (hg : Ok (kLegs (kNode X n)) G)
    (C : ∀ i, CutSolver (Node (n i))) (hc : Ok (kSolver (kNode X n)) C)
    (a : ∀ i, Fin (n i)) (ha : Ok (kFin X n) a)
    (s : ∀ i, List (Fin (n i))) (hs : Ok (kFin X n).seq s) :
    Ok (kCandidates X n) (fun i => Near.table (P i) (G i) (C i) (a i) (s i)) := by
  have hl := ((Limited.of_read hn).add (.const X 1)).poly 2
  have hq := ((Fits.fin hn).on.seq (.of_read hs.length)).pair ((Fits.mask hn).on.seq hl)
  let g := fun i => Near.push (P i) (G i) (C i) (a i)
  let K := kCandidates X n
  have hv : Ok ((kFin X n).arr (K.arr K)) g := by
    apply Ok.lam2
    intro Y f x hx r hr
    exact Rules.ConstrainedForest.Near.push Y _ (hn.pull f) (fun i => P (f i)) (hp.weaken f)
      _ (hg.weaken f) (fun i => C (f i)) (hc.weaken f) _ (ha.weaken f) x hx r hr
  have hu := Rules.ConstrainedForest.Near.initial X n hn P @hp G hg C @hc a ha
  refine hq.foldr (f:=g) hs hu @hv ?_
  intro i u v he
  obtain ⟨h1,h2⟩ := candidates_bound (P i) (G i) (C i) (a i) v
  refine ⟨⟨?_,by simp⟩,h2,by simp⟩
  change (Near.table (P i) (G i) (C i) (a i) v).1.length ≤ (s i).length
  rw [h1,he,List.length_append]
  omega

abbrev Rules.ConstrainedForest.Near.table := nearCost
pt_derive Near.capped
pt_derive Instance.TrailSystem.smallCuts
end ConstrainedForest.PT
