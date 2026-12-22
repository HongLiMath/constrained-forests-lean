import PTInitial
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! A pivot spends at least one occurrence. The two induced sides partition the remaining list, even with repeated entries. -/
open Cuts FG BSet Strata Planar
namespace Trimming
variable {n : Nat} (p : Rat) (G : FG.Graph (Mask n))
def kids (S : List (Mask n)) :=
  if S.length ≤ 21 then [] else
  (Cuts.pivot G S).elim [] fun A =>
    [firstSide (without S A) G,otherSide (without S A) G]
def tagAt (S : List (Mask n)) :=
  if S.length ≤ 21 then fan p S else
  (Cuts.pivot G S).elim [] fun A =>
    ternary p (unite S) A (unite (firstSide (without S A) G))
      (unite (otherSide (without S A) G)) [] []
pt_derive kids
pt_derive tagAt

theorem smaller {α : Type} [DecidableEq α] (S : List α) (a : α) (ha : a ∈ S) :
    (without S a).length < S.length := by
  induction S with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : x=a
    · subst x
      simpa [without] using Nat.lt_succ_of_le (List.length_filter_le (fun y => decide (y ≠ a)) xs)
    have hh := ih ((List.mem_cons.mp ha).resolve_left (Ne.symm h))
    simpa [without,h] using hh

theorem parts {α : Type} (S : List α) (X : BSet α) :
    (splitLeft X S).length+(splitRight X S).length = S.length := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    cases e : X x <;> simp [splitLeft,splitRight,e] at ih ⊢ <;> omega

def measure (S : List (Mask n)) := S.length+1
theorem light (S : List (Mask n)) :
    ((kids G S).map measure).sum ≤ measure S := by
  unfold kids
  split
  · exact Nat.zero_le _
  cases e : Cuts.pivot G S with
  | none => exact Nat.zero_le _
  | some a =>
    have h := smaller S a (List.mem_of_find?_eq_some e)
    have hl : (firstSide (without S a) G).length + (otherSide (without S a) G).length =
        (without S a).length := parts (without S a) (side (without S a) G)
    simp only [Option.elim_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,measure]
    omega

theorem expansion (k : Nat) (S : List (Mask n)) :
    Cuts.trim p G (k+1) S = tagAt p G S ++ (kids G S).flatMap (Cuts.trim p G k) := by
  rw [Cuts.trim,tagAt,kids]
  by_cases h : S.length ≤ 21
  · simp [h]
  simp only [if_neg h]
  cases Cuts.pivot G S <;> simp [ternary]

theorem cost (X : Scope) (n : X.dom → Nat) (hn : WI X n)
    (p : X.dom → Rat) (hp : WQ X p) (G : ∀ i, FG.Graph (Mask (n i)))
    (hG : Ok ((kMask X n).pair (kMask X n)).seq G)
    (k : X.dom → Nat) (hk : WI X k) (S : ∀ i, List (Mask (n i)))
    (hS : Ok (kMask X n).seq S) :
    Ok (kBook X n) (fun i => Cuts.trim (p i) (G i) (k i) (S i)) := by
  let K := (kMask X n).seq
  have hf : Ok (K.arr K.seq) (fun i => kids (G i)) := by
    intro Y r x hx
    exact Rules.ConstrainedForest.PT.Trimming.kids Y _ (hn.pull r) _ (hG.weaken r) x hx
  have hg : Ok (K.arr (kBook X n)) (fun i => tagAt (p i) (G i)) := by
    intro Y r x hx
    exact Rules.ConstrainedForest.PT.Trimming.tagAt Y _ (hn.pull r) _ (hp.pull r) _ (hG.weaken r) x hx
  exact Descent.cost (f:=fun i => kids (G i)) (g:=fun i => tagAt (p i) (G i))
    (fun _ => measure) (fun _ _ => Nat.succ_pos _) (fun i => light (G i))
    (fun i => Cuts.trim (p i) (G i)) (fun _ _ => rfl) (fun i => expansion (p i) (G i))
    @hf @hg hS hk (Read.one (a:=fun i => (S i).length) One.succ hS.length)
    (fun _ h => ((Fits.mask hn).on.seq h).weaken fun _ _ he =>
      ⟨Nat.le_trans (Nat.le_succ _) he,by simp⟩)
end Trimming
abbrev Rules.ConstrainedForest.Cuts.trim := Trimming.cost
end ConstrainedForest.PT
