import ForkLayout
import GateFork
/-! A right bracketing of the short spans cut off by the greedy interface scan. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

def bracket (p : Rat) (F : Nat → List (Mask n)) (b : Nat → Bool) :
    Nat → Nat → Nat → Book n
  | 0, _, _ => []
  | k+1, i, j =>
    if j ≤ i+10 then fan p (cutSpan F i j) else
    match seekGate b (i+1) with
    | none => []
    | some t =>
      forkAt p (unite (cutSpan F i j)) (unite (cutSpan F i t)) (unite (cutSpan F t j))
        (fan p (cutSpan F i t)) (bracket p F b k t j)

structure Compact (p : Rat) (ok : Mask n → Prop) (q : Branch n) : Prop where
  same : q.p = p
  few : q.kids.length ≤ 10
  parent : ok q.top
  children : ∀ A ∈ q.kids, ok A

variable {F : Nat → List (Mask n)} {b : Nat → Bool} {ok : Mask n → Prop}
    {i j k m : Nat}
structure BracketData (P : Mask n) (V : List (Mask n)) (F : Nat → List (Mask n))
    (b : Nat → Bool) (m : Nat) (tip ok : Mask n → Prop) : Prop where
  order : PrefixOrder V F
  parts : Division P V
  dense : DenseGaps V.length b
  ends : ∀ A ∈ V, tip A ∧ ok A
  spans : ∀ i j, b i = true → b j = true → i < j → j ≤ i+m → ok (unite (cutSpan F i j))

namespace BracketData
variable (h : BracketData P V F b m tip ok)
include h
theorem small_span (hi : b i = true) (hj : b j = true) (he : i < j)
    (hu : j ≤ i+m) (hk : j ≤ i+10) :
    Layout tip (Compact p ok) (unite (cutSpan F i j)) (fan p (cutSpan F i j)) := by
  have hr := (h.dense.range _ hj).2
  have hb : j ≤ V.length := by omega
  have hs := h.order.portion_sub i hb
  have hl := h.order.portion_size (Nat.le_of_lt he) hb
  exact Layout.fan (h.parts.limit hs) (h.order.portion_live he hb)
    (fun _ => ⟨rfl,by dsimp; omega,h.spans _ _ hi hj he hu,
      fun _ ha => (h.ends _ (hs.incl _ ha)).2⟩)
    (fun _ ha => (h.ends _ (hs.incl _ ha)).1)

theorem build (hi : b i = true) (hj : b j = true) (he : i < j)
    (hu : j ≤ i+m) (hk : j ≤ i+k) :
    Layout tip (Compact p ok) (unite (cutSpan F i j)) (bracket p F b k i j) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [bracket]
    split
    next hs => exact h.small_span hi hj he hu hs
    next hs =>
      obtain ⟨t,ht,ha,hb,hc,hd⟩ := h.dense.middle hi hj (by omega)
      rw [ht]
      have hr := (h.dense.range _ hj).2
      have hm := h.order.fork_division h.parts ha hc (by omega)
      apply Layout.forkAt hm _ (h.small_span hi hd ha (by omega) hb)
        (ih hd hc (by omega) (by omega))
      refine ⟨rfl,by simp,h.spans _ _ hi hj he hu,?_⟩
      intro A hA
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
      rcases hA with rfl|rfl
      · exact h.spans _ _ hi hd ha (by omega)
      · exact h.spans _ _ hd hj hc (by omega)
end BracketData
end ConstrainedForest.Strata
