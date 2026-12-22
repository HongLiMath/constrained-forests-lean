import LabelledTree
/-! Integrating crossing capacities along a greedy tree, with a
constant allowable deficiency up to a given backup price. -/
set_option autoImplicit false
namespace ConstrainedForest.Ends
open Strata Kruskal Planar BSet
variable {n : Nat} {P : Mask n} {α : Type} {B D : Group n}
    {E : Ends n α} {xs ys es : List α} {w r : α → Rat} {a t U : Rat}

def Cover (E : Ends n α) (P : Mask n) (B : Group n) (ys : List α) (r : α → Rat) (t : Rat) :=
  ∀ D, B.refines D → ¬ One P D → D.rank P-1 ≤ E.between D ys r + t

def Backup (E : Ends n α) (P : Mask n) (B : Group n) (xs : List α) (w : α → Rat) (U : Rat) :=
  ∀ D, B.refines D → ¬ One P D → ∃ e ∈ xs, E.openEdge D e = true ∧ w e ≤ U

def residual (E : Ends n α) (B : Group n) (ys : List α) (r w : α → Rat) (a : Rat) :=
  E.between B ys fun i => r i*(w i-a)

theorem residual_nn (hw : ∀ i ∈ ys, E.openEdge B i = true → a ≤ w i)
    (hr : ∀ i ∈ ys, 0 ≤ r i) : 0 ≤ E.residual B ys r w a := by
  apply rs_nonneg
  intro i hi
  cases he : E.openEdge B i with
  | false => rw [ind_false,Rat.mul_zero]; exact Rat.le_refl
  | true =>
    rw [ind_true,Rat.mul_one]
    exact Rat.mul_nonneg (hr _ hi) (by have := hw _ hi he; grind)

theorem interval_payment {b : Rat} (hc : B.refines D)
    (hw : ∀ i ∈ ys, E.openEdge B i = true → b ≤ w i)
    (hr : ∀ i ∈ ys, 0 ≤ r i) (a : Rat) :
    (b-a)*E.between B ys r + E.residual D ys r w b ≤ E.residual B ys r w a := by
  unfold residual between
  rw [← rs_smul,← rs_add]
  apply rs_mono
  intro i hi
  cases he : E.openEdge D i with
  | true =>
    rw [persist hc he,ind_true]
    grind
  | false =>
    rw [ind_false,Rat.mul_zero,Rat.add_zero]
    cases he' : E.openEdge B i with
    | false => simp; exact Rat.le_refl
    | true =>
      have := Rat.mul_le_mul_of_nonneg_left (hw i hi he') (hr i hi)
      rw [ind_true]
      grind

theorem absorb_step {a b u d m t x y z k : Rat} (hab : a ≤ b)
    (hk : k = d+1) (hc : k-1 ≤ m+t) (hp : (b-a)*m + y ≤ x)
    (hz : z ≤ b*(d-1) + y + t*(u-b)) : b+z ≤ a*(k-1) + x + t*(u-a) := by
  subst k
  have := Rat.mul_le_mul_of_nonneg_left hc (show 0 ≤ b-a by grind)
  grind

theorem Scan.account (h : E.Scan xs w P B es) (hs : E.supported P xs)
    (hl : Live P) (hy : ∀ i ∈ ys, i ∈ xs) (hr : ∀ i ∈ ys, 0 ≤ r i)
    (ht : 0 ≤ t) (hc : E.Cover P B ys r t) (hu : t=0 ∨ E.Backup P B xs w U)
    (hw : ∀ i ∈ xs, E.openEdge B i = true → a ≤ w i) (ha : t=0 ∨ a ≤ U) :
    rs es w ≤ a*(B.rank P-1) + E.residual B ys r w a + t*(U-a) := by
  induction h generalizing a with
  | @stop B ho =>
    obtain ⟨x,hx⟩ := hl
    have hn := residual_nn (a:=a) (fun i hi => hw i (hy _ hi)) hr
    have hu' : 0 ≤ t*(U-a) := by
      rcases ha with rfl|he
      · rw [Rat.zero_mul]; exact Rat.le_refl
      · exact Rat.mul_nonneg ht (by grind)
    rw [B.rank_one hx (fun _ hy => ho _ _ hx hy),rs_nil]
    exact (show ∀ a b c : Rat, 0 ≤ b → 0 ≤ c → 0 ≤ a*(1-1)+b+c by intros; grind) _ _ _ hn hu'
  | @take B e es he _ ih =>
    obtain ⟨hx,hz⟩ := hs _ he.mem
    have hn : ¬One P B := fun ho =>
      Bool.noConfusion ((fresh_iff.mp he.fresh).symm.trans (ho _ _ hx hz))
    have hb : B.refines (E.merge B e) := B.refines_join _ _
    have hp : t=0 ∨ w e ≤ U := by
      rcases hu with h0|hu
      · exact .inl h0
      obtain ⟨i,hi,hh,he'⟩ := hu B B.finer hn
      exact .inr (Rat.le_trans (he.min i hi hh) he')
    have ih' := ih (a:=w e) (fun D hd => hc D (Blocks.finer_trans hb hd))
      (hu.imp_right fun h D hd => h D (Blocks.finer_trans hb hd))
      (fun i hi hh => he.min i hi (persist hb hh)) hp
    rw [rs_cons]
    exact absorb_step (hw _ he.mem he.fresh) (B.rank_join hx hz (fresh_iff.mp he.fresh))
      (hc B B.finer hn) (interval_payment hb (fun i hi => he.min i (hy _ hi)) hr a) ih'

theorem Scan.bound (h : E.Scan xs w P B es) (hs : E.supported P xs)
    (hl : Live P) (hy : ∀ i ∈ ys, i ∈ xs) (hr : ∀ i ∈ ys, 0 ≤ r i)
    (ht : 0 ≤ t) (hc : E.Cover P B ys r t) (hu : t=0 ∨ E.Backup P B xs w U)
    (hw : ∀ i ∈ xs, 0 ≤ w i) (ha : 0 ≤ U) :
    rs es w ≤ rs ys (fun i => r i*w i) + t*U := by
  have he := h.account hs hl hy hr ht hc hu (a:=0) (fun i hi _ => hw i hi) (.inr ha)
  have hd : E.residual B ys r w 0 ≤ rs ys (fun i => r i*w i) := by
    apply rs_mono
    intro i hi
    have hv := Rat.mul_nonneg (hr i hi) (hw i (hy _ hi))
    cases E.openEdge B i <;> simp only [ind_true,ind_false,Rat.mul_zero,Rat.mul_one] <;> grind
  exact (show ∀ a b c d t u : Rat, a ≤ 0*(b-1)+c+t*(u-0) → c ≤ d →
    a ≤ d+t*u by intros; grind) _ _ _ _ _ _ he hd

end ConstrainedForest.Ends
