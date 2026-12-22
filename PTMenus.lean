import PTGates
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! A fixed cap is a parameter of the polynomial, never a unary exponent supplied by an input. -/
open Cuts Strata Planar BSet FG
def moreChoices {α : Type} (V : List α) (Y : List (List α)) :=
  V.head?.elim [[]] (fun x => Y ++ Y.map (fun S => x::S))
pt_derive moreChoices

theorem menuCost {X : Scope} {A : X.dom → Type} {K : Kind X A}
    (b : Nat) (V : ∀ i, List (A i)) (h : Ok K.seq V) :
    Ok K.seq.seq (fun i => choices ((V i).take b)) := by
  induction b generalizing V with
  | zero =>
    simp only [List.take_zero,choices]
    exact (Ok.nil _).cons (Ok.nil _)
  | succ b ih =>
    have hh := Rules.ConstrainedForest.PT.moreChoices X A K V h _ (ih _ h.tail)
    exact hh.congr fun i => by cases V i <;> simp [moreChoices,choices]

def smallMenu {α : Type} (V : List α) := choices (V.take 24)
theorem Rules.ConstrainedForest.PT.smallMenu (X : Scope) (A : X.dom → Type) (K : Kind X A)
    (V : ∀ i, List (A i)) (h : Ok K.seq V) :
    Ok K.seq.seq (fun i => _root_.ConstrainedForest.PT.smallMenu (V i)) :=
  menuCost 24 V h

variable {n : Nat}
theorem smallWeak (h : Mask n → Rat) (t : Rat) (V : List (Mask n)) :
    (if V.length ≤ 24 then
      (smallMenu V).find? fun S =>
        decide (2 ≤ S.length) && decide (S.length < V.length) && decide (h (unite S) ≤ 2+t)
    else none) = weakSet h t V := by
  by_cases hl : V.length ≤ 24
  · simp only [weakSet,if_pos hl,smallMenu,List.take_of_length_le hl]
  simp only [weakSet,if_neg hl]

pt_via Cuts.weakSet using smallWeak
pt_derive Cuts.splitOnce

def splitStage (h : Mask n → Rat) (a : Nat → Rat) (q : Branch n) (j : Nat) (L : Book n) :=
  (Strata.splice q.top L (splitOnce h (a (j+1)))).take q.kids.length
pt_derive splitStage

theorem rebuilt_mem {D : Book n} {A : Mask n} {r : Branch n} (hr : r ∈ rebuild D A) : r ∈ D := by
  have h := (treeRows D n).2
  unfold rebuild readTree at hr
  split at hr
  next u e => exact (h u (List.mem_of_find?_eq_some e)).2.2 r hr
  contradiction

theorem splitForm (h : Mask n → Rat) (t : Rat) (q r : Branch n) (hr : r ∈ splitOnce h t q) :
    r.kids.length ≤ q.kids.length+1 ∧ r.p = q.p := by
  unfold splitOnce at hr
  split at hr
  · rw [List.mem_singleton.mp hr]; exact ⟨Nat.le_succ _,rfl⟩
  next S he =>
    rcases List.mem_cons.mp hr with rfl|hs
    · simp only [shrink,List.length_append,List.length_cons,List.length_nil,removePath]
      exact ⟨Nat.succ_le_succ (List.length_filter_le ..),trivial⟩
    rw [List.mem_singleton.mp hs]
    unfold weakSet at he
    split at he
    case isFalse => contradiction
    have hh := List.find?_some he
    simp only [Bool.and_eq_true,decide_eq_true_iff] at hh
    exact ⟨Nat.le.step (Nat.le_of_lt hh.1.2),rfl⟩

theorem levelSize (h : Mask n → Rat) (a : Nat → Rat) (q : Branch n) (j : Nat) :
    (levels h a q j).length ≤ q.kids.length+1 ∧ ∀ r ∈ levels h a q j,
      r.kids.length ≤ q.kids.length+j ∧ r.p=q.p := by
  induction j with
  | zero => simp [levels]
  | succ j ih =>
    rw [levels]
    refine ⟨Nat.le.step (List.length_take_le ..),?_⟩
    intro r hr
    obtain ⟨u,hu,hr⟩ := List.mem_flatMap.mp (rebuilt_mem (List.mem_of_mem_take hr))
    obtain ⟨hl,he⟩ := splitForm _ _ u r hr
    obtain ⟨hk,hp⟩ := ih.2 u hu
    exact ⟨by omega,he.trans hp⟩

theorem FitsOn.branch {X : Scope} {n b : X.dom → Nat} {P : X.dom → Rat → Prop}
    (hn : WI X n) (hb : Limited X b) (hp : FitsOn (kRat X) P) :
    FitsOn (kBranch X n) (fun i q => q.kids.length ≤ b i ∧ P i q.p) := by
  have hm := (Fits.mask hn).on
  have hf := (hm.pair ((hm.seq hb).pair hp)).field (B:=fun i => Branch (n i))
    (fun _ q => (q.top,q.kids,q.p)) (by intro i a b h; cases a; cases b; simp_all)
  exact hf.weaken fun _ _ h => ⟨trivial,⟨h.1,by simp⟩,h.2⟩

theorem levelsCost (X : Scope) (n : X.dom → Nat) (hn : WI X n)
    (h : ∀ i, Mask (n i) → Rat) (hh : Ok ((kMask X n).arr (kRat X)) h)
    (a : X.dom → Nat → Rat) (ha : Ok ((kNat X).arr (kRat X)) a)
    (q : ∀ i, Branch (n i)) (hq : Ok (kBranch X n) q) (k : X.dom → Nat) (hk : WI X k) :
    Ok (kBook X n) (fun i => levels (h i) (a i) (q i) (k i)) := by
  have hu : Ok (kMask X n).seq (fun i => (q i).kids) := hq.2.1
  have hp : WQ X (fun i => (q i).p) := hq.2.2
  have hr : FitsOn (kRat X) (fun i v => v = (q i).p) :=
    (FitsOn.mem (Codec.rat X) (Ok.cons (K:=kRat X) hp (Ok.nil _))).weaken
      fun _ _ h => List.mem_singleton.mpr h
  have hb := Limited.of_read hu.length
  have hf := (FitsOn.branch hn (hb.add (.of_read hk)) hr).seq (hb.add (.const X 1))
  refine hf.iterate (fun i => levels (h i) (a i) (q i)) hk ?_ (hq.cons (Ok.nil _)) ?_
  · intro i j hj
    have hv := levelSize (h i) (a i) (q i) j
    exact ⟨hv.1,fun r he => ⟨Nat.le_trans (hv.2 r he).1 (Nat.add_le_add_left hj _),(hv.2 r he).2⟩⟩
  intro Y f j hj _ hu
  have hx := Rules.ConstrainedForest.PT.splitStage Y _ (hn.pull f)
    (fun i => h (f i)) (hh.weaken f) (fun i => a (f i)) (ha.weaken f)
    _ (hq.weaken f) j hj _ hu
  exact hx.congr fun i => by simp only [levels.eq_2,splitStage]

abbrev Rules.ConstrainedForest.Cuts.levels := levelsCost
pt_derive Cuts.levelStable
pt_derive Cuts.inSync
pt_derive Cuts.chosenLevel
end ConstrainedForest.PT
