import DisjointSides
/-! Dual prices define a pseudometric even with repeated or trivial traces. -/
set_option autoImplicit false
namespace ConstrainedForest.Planar
open Kruskal BSet
variable {n : Nat} {P Q : Mask n} {d : Table n} {xs : List (Mask n)} {w : Mask n → Rat}

theorem Padded.restrict (h : Padded P d) (hs : sub Q P) : Padded Q d := by
  intro s ht
  obtain ⟨F,hf,hk⟩ := h s ht
  refine ⟨F,fun r => ⟨(hf r).eqv,?_,?_⟩,fun x hx => hk x (hs _ hx)⟩
  · exact fun hx hy => (hf r).short (hs _ hx) (hs _ hy)
  · exact fun hx hy => (hf r).padded (hs _ hx) (hs _ hy)

theorem bits_tri (a b c : Bool) :
    ind (a != c) ≤ ind (a != b)+ind (b != c) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem split_pseudo (hw : ∀ X ∈ xs, 0 ≤ w X) (P : Mask n) :
    Pseudo P (splitDist xs w) := by
  constructor
  · intro a b _ _
    exact rs_nonneg (fun X hx => Rat.mul_nonneg (hw X hx) (ind_nonneg _))
  · intro a _
    exact rs_eq_zero (fun _ _ => by simp)
  · intro a b _ _
    exact rs_congr (fun _ _ => by rw [bne_comm])
  · intro a b c _ _ _
    unfold splitDist
    rw [← rs_add]
    apply rs_mono
    intro X hx
    rw [← Rat.mul_add]
    exact Rat.mul_le_mul_of_nonneg_left (bits_tri _ _ _) (hw X hx)

theorem split_zero {a b : Fin n} (h : ∀ X ∈ xs, X a = X b) : splitDist xs w a b = 0 :=
  rs_eq_zero (fun X hx => by simp [h X hx])

variable {α : Type} {C : CutSolver α} {site : Fin n → α} {G : List (Leg α)}
open Trace
theorem pullback (hc : MinSource C) (hw : ∀ X ∈ xs, 0 ≤ w X)
    {F : α → Fin n} (hf : ∀ a, P a = true → F (site a) = a) :
    rs xs (fun X => w X * value P site G C X) ≤
    rs G (fun e => splitDist xs w (F e.x) (F e.y)) := by
  unfold splitDist
  rw [rs_swap]
  apply rs_mono
  intro X hx
  have hy : matchesAt P site X (fun y => X (F y)) := by
    intro a ha; exact congrArg X (hf _ ha)
  rw [rs_smul]
  exact Rat.mul_le_mul_of_nonneg_left (extends_min hc hy).2.1 (hw X hx)
end ConstrainedForest.Planar
