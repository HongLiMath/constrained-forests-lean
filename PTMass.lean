import PTShort
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Remaining capacities along a prefix stay on the grid of the initial capacity and the listed weights. -/
open Kruskal
noncomputable abbrev kOutcome := Shape.ConstrainedForest.Outcome
noncomputable abbrev kLaw {X : Scope} {A : X.dom → Type} (K : Kind X A) := (kOutcome X A K).seq

namespace Mass
variable {α : Type}
def useAt (w : α → Rat) (b : Rat) (u : α) := b - least b (w u)
def left (w : α → Rat) (b : Rat) (s : List α) := s.foldl (useAt w) b
pt_derive useAt

theorem grid (w : α → Rat) (xs : List α) {b : Rat} {d k : Nat} (hb : OnGrid d k b)
    (h : ∀ x ∈ xs, OnGrid d k (w x)) : OnGrid d (k+xs.length) (left w b xs) := by
  induction xs generalizing b k with
  | nil => exact hb
  | cons a xs ih =>
    have hv : OnGrid d k (least b (w a)) := by
      unfold least
      split
      · exact hb
      exact h a (by simp)
    rw [List.length_cons,show k+(xs.length+1)=k+1+xs.length by omega]
    exact ih (hb.sub hv) (fun x hx => (h x (List.mem_cons_of_mem _ hx)).mono (Nat.le_succ _))

theorem collect (w : α → Rat) (s : List α) (b : Rat) :
    (List.ofFn fun j : Fin s.length => (left w b (s.take j.val),s.get j)).map
      (fun q => Outcome.mk (least q.1 (w q.2)) q.2) = PrefixLaw.takeMass w s b := by
  change (Form.scan (useAt w) b s).map _ = _
  induction s generalizing b with
  | nil => rfl
  | cons a s ih =>
    rw [scan_cons,List.map_cons,ih,PrefixLaw.takeMass]
    rfl
end Mass

theorem remainingCost (X : Scope) (A : X.dom → Type) (K : Kind X A)
    (w : ∀ i, A i → Rat) (hw : Ok (K.arr (kRat X)) w) (b : X.dom → Rat) (hb : Ok (kRat X) b)
    (s : ∀ i, List (A i)) (hs : Ok K.seq s) :
    WQ X (fun i => Mass.left (w i) (b i) (s i)) := by
  let T := fun i => b i :: (s i).map (w i)
  let t := fun i => (arr Word.frac (T i)).size
  have hl : Limited X t := Limited.size (Codec.rat X).seq (Ok.cons hb (Ok.map (p:=w) hs @hw))
  have hf : Ok ((kRat X).arr (K.arr (kRat X))) (fun i => Mass.useAt (w i)) := by
    apply Ok.lam2
    intro Y f x hx y hy
    exact Rules.ConstrainedForest.PT.Mass.useAt Y _ (K.pre f) (fun i => w (f i)) (hw.weaken f)
      x hx y hy
  have hg := FitsOn.grid (hl.add (.of_read hs.length))
  refine hg.foldl (f:=fun i => Mass.useAt (w i)) hs hb @hf ?_
  intro i u v e
  obtain ⟨d,hd,hu⟩ := GridFor.arr (T i)
  have he : t i+u.length ≤ t i+(s i).length := by rw [e,List.length_append]; omega
  refine ⟨d,hd.mono (Nat.le_add_right ..),?_⟩
  apply OnGrid.mono _ he
  apply Mass.grid _ _ (hu (b i) (by simp [T]))
  intro x hx
  exact hu _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,by simp [e,hx],rfl⟩))

abbrev Rules.ConstrainedForest.PT.Mass.left := remainingCost
pt_via PrefixLaw.takeMass using Mass.collect
pt_derive PrefixLaw.pool
pt_derive PrefixLaw.lottery
end ConstrainedForest.PT
