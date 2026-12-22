import SpanningVectors
/-! Fixed-size trees turn marginal domination into equality when
the prescribed total is the rank. -/
set_option autoImplicit false
namespace ConstrainedForest
open Planar Kruskal Strata
variable {α β : Type} {n : Nat} {E : Ends n α} {P : Mask n} {B : Group n}
    {xs : List α} {r : α → Rat} {m : Law (List α)}

theorem Law.mean_congr {a : Law β} {f g : β → Rat}
    (h : ∀ i ∈ a, f i.val = g i.val) : a.mean f = a.mean g :=
  rs_congr fun i hi => congrArg (i.prob * ·) (h _ hi)

def ExactMargins (xs : List α) (r : α → Rat) (m : Law (List α)) :=
  ∀ w, m.mean (fun t => rs t w) = rs xs (fun i => r i * w i)

namespace Ends
theorem Packed.fixed (h : E.Packed P B xs r m) (c : Rat) :
    m.mean (fun t => rs t (fun _ => c)) = (B.rank P - 1)*c := by
  rw [← h.valid.constant ((B.rank P - 1)*c)]
  apply Law.mean_congr
  intro i hi
  have he := (h.trees i hi).2.2.2.2
  rw [rs_const]
  exact congrArg (· * c) (show (i.val.length : Rat) = B.rank P - 1 by grind)

theorem Packed.exact_nn (h : E.Packed P B xs r m) (ht : rs xs r = B.rank P-1)
    (w : α → Rat) (hw : Nonnegative xs w) :
    m.mean (fun t => rs t w) = rs xs (fun i => r i * w i) := by
  apply Rat.le_antisymm (h.loads w hw)
  let c := rs xs w
  have hn : Nonnegative xs (fun i => c - w i) := by
    intro i hi
    have he : w i ≤ c := rs_ge hw hi
    grind
  have hp := h.loads _ hn
  simp only [rs_sub,(show ∀ a b d : Rat, a*(b-d) = a*b-a*d by intros; grind),Law.mean_sub,rs_mul,h.fixed,ht] at hp
  grind

theorem Packed.exact_margins (h : E.Packed P B xs r m) (ht : rs xs r = B.rank P-1) :
    ExactMargins xs r m := by
  intro w
  let v := fun i => if w i < 0 then -w i else 0
  have hn : Nonnegative xs v := by intro i _; simp only [v]; split <;> grind
  have hp : Nonnegative xs (fun i => w i + v i) := by intro i _; simp only [v]; split <;> grind
  have he := h.exact_nn ht _ hp
  simp only [rs_add,Rat.mul_add,Law.mean_add,h.exact_nn ht _ hn] at he
  grind

theorem SpanningVector.decompose {M : Decomposer α} (h : E.SpanningVector P B xs r)
    (hm : ConvexRecovery M) (hs : E.supported P xs) (hp : Live P) :
    let m := E.distribution B xs r M
    E.Packed P B xs r m ∧ ExactMargins xs r m := by
  have he := Ends.decompose hm hs hp h.nonneg (h.cover hs)
  exact ⟨he,he.exact_margins h.total⟩
end Ends
end ConstrainedForest
