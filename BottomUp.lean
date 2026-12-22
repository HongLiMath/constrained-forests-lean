import ShrinkBudget
/-! Bottom-up construction with a tree at each current child and an arbitrary certified selector. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open Planar BSet FG Strata
variable {n : Nat} {P A B D : Mask n} {V S U W : List (Mask n)} {G : FG.Graph (Mask n)}
    {L R : Book n} {p e t : Rat} {w : Mask n → Mask n → Rat} {h : Mask n → Rat}
    {tip ok : Mask n → Prop} {rule : Branch n → Prop} {q : Branch n} {k : Nat}

variable (pick : List (Mask n) → List (Mask n)) (p : Rat)
def onSet (p : Rat) (S : List (Mask n)) : Branch n := ⟨unite S,S,p⟩
def combineAt (p : Rat) (S : List (Mask n)) (f : Mask n → Book n) :=
  onSet p S :: S.flatMap f
def plugIn (p : Rat) (S : List (Mask n)) (f : Mask n → Book n) (A : Mask n) :=
  if A=unite S then combineAt p S f else f A
def bottom : Nat → List (Mask n) → (Mask n → Book n) → Book n
  | 0,_,_ => []
  | k+1,V,f =>
    let S := pick V
    if S.length < V.length then bottom k (shrink V S) (plugIn p S f) else combineAt p S f

structure Allows (P : Mask n) (state : List (Mask n) → Prop) (rule : Branch n → Prop) : Prop where
  valid : ∀ V, Division P V → 2 ≤ V.length → state V →
    Subfamily V (pick V) ∧ 2 ≤ (pick V).length ∧ rule (onSet p (pick V)) ∧
      ((pick V).length < V.length → state (shrink V (pick V)))

variable {pick p} {state : List (Mask n) → Prop} {f : Mask n → Book n}
theorem plugIn_layout (hf : ∀ A ∈ V, Layout tip rule A (f A))
    (hc : Layout tip rule (unite S) (combineAt p S f)) :
    ∀ A ∈ shrink V S, Layout tip rule A (plugIn p S f A) := by
  intro A ha
  unfold plugIn
  split
  next he => rw [he]; exact hc
  next he =>
    have hr := (List.mem_append.mp ha).resolve_right (fun h => he (List.mem_singleton.mp h))
    exact hf _ (mem_removePath.mp hr).1

theorem Allows.build (h : Allows pick p P state rule) (hd : Division P V) (hm : 2 ≤ V.length)
    (hs : state V) (hk : V.length ≤ k) (hf : ∀ A ∈ V, Layout tip rule A (f A)) :
    Layout tip rule P (bottom pick p k V f) := by
  induction k generalizing V f with
  | zero => omega
  | succ k ih =>
    obtain ⟨hu,hh,hr,ht⟩ := h.valid _ hd hm hs
    have ha : Layout tip rule (unite (pick V)) (combineAt p (pick V) f) :=
      Layout.node (q:=onSet p (pick V)) ⟨hd.limit hu,hh⟩ hr
        (f:=f) (fun _ hx => hf _ (hu.incl _ hx))
    rw [bottom]
    split
    next hl =>
      obtain ⟨h1,h2⟩ := shrink_many hd.unique hu hh hl
      have hn := List.exists_mem_of_ne_nil (pick V) (by intro he; rw [he] at hh; contradiction)
      exact ih (shrink_division hd hu hn) h1 (ht hl) (by omega) (plugIn_layout hf ha)
    next hl =>
      rw [same_union hd hu (by omega)] at ha
      exact ha
end ConstrainedForest.Cuts
