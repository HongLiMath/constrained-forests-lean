import Market
/-! Row costs in the terminal graph. For incompatible links we may
keep all internal links, as the normalized row is nonnegative. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet Off Kruskal Paint
section
variable {α δ : Type}
theorem eval_add (G : List (Leg α)) (f g : α → α → Rat) :
    evaluate G (fun a b => f a b + g a b) = evaluate G f + evaluate G g := by
  unfold evaluate
  simp only [Rat.mul_add,rs_add]
theorem eval_sub (G : List (Leg α)) (f g : α → α → Rat) :
    evaluate G (fun a b => f a b - g a b) = evaluate G f - evaluate G g := by
  unfold evaluate
  rw [← rs_sub]
  apply rs_congr
  intro e _
  grind
theorem eval_mul (G : List (Leg α)) (k : Rat) (f : α → α → Rat) :
    evaluate G (fun a b => k*f a b) = k*evaluate G f := by
  unfold evaluate
  rw [← rs_smul]
  apply rs_congr
  intro e _
  rw [← Rat.mul_assoc,Rat.mul_comm _ k,Rat.mul_assoc]
theorem eval_sum (G : List (Leg α)) (xs : List δ) (f : α → α → δ → Rat) :
    evaluate G (fun a b => rs xs (f a b)) = rs xs (fun i => evaluate G (fun a b => f a b i)) := by
  unfold evaluate
  rw [rs_swap xs]
  apply rs_congr
  intro e _
  rw [rs_smul]
end

namespace Instance.TrailSystem
variable {I : Instance} {l : Nat} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (X : Fin l → I.Cut)
def tone := shade (hue X) none
def onColors (w : Color l → Color l → Rat) :=
  evaluate (H.market d M) (fun a b => w (tone (I:=I) X a) (tone (I:=I) X b))
def surpluses := rs (List.finRange l) (fun i => H.bar d M (X i)-2)
def incompatible := H.onColors d M X (fun a b => ind (conflict I X a b))

variable {H d M X} {s : I.Site} (h : H.Arena d M s) (hx : H.Marking d M X)
include hx
theorem Marking.degrees : H.onColors d M X exposure =
    rs (List.finRange l) (fun i => H.bar d M (X i)) := by
  unfold onColors exposure tone
  rw [eval_sum]
  simp only [shade_flag hx.apart,market_cut]
theorem Marking.quarter_total :
    4*H.onColors d M X (quarter I X) = 2*H.surpluses d M X + 4*(l:Rat) -
      H.incompatible d M X := by
  have ht := hx.degrees
  unfold onColors at ht
  unfold onColors quarter incompatible surpluses
  rw [eval_mul,eval_sub,eval_mul,ht,rs_sub,rs_const,List.length_finRange,onColors]
  exact (show ∀ a b c : Rat, 4*(1/4 * (2*a-b))=2*(a-c*2)+4*c-b by intros; grind) _ _ _

omit hx in
theorem Marking.third {Y : Fin 2 → I.Cut} (hy : H.Marking d M Y) :
    2*H.onColors d M Y ink =
      H.bar d M (Y 0) + H.bar d M (Y 1) + H.bar d M (cup (Y 0) (Y 1)) := by
  unfold onColors tone
  rw [← eval_mul,← market_cut,← market_cut,← market_cut,← eval_add,← eval_add]
  apply rs_congr
  intro e _
  dsimp only
  rw [three_ink]
  simp only [shade_flag hy.apart,up_cup]

include h
theorem Arena.marked_load :
    totalLoad (I:=I) X (H.outerLinks d M) ≤ H.surpluses d M X := by
  apply rs_mono_fin
  intro i
  obtain ⟨ha,hb,_⟩ := (h.placed.in_small h.ready).mp (hx.small i)
  exact h.placed.bar_excess h.ready ha hb
theorem Arena.first {A : Palette I (Color l)}
    (he : A.outer = M.paint H.P (H.exterior d) X) :
    A.B₁ H d ≤ H.surpluses d M X := by
  rw [Palette.B₁,he]
  exact Rat.le_trans (M.paint_cost _ _ _ (fun i => h.placed.exterior_cover h.ready (hx.small i)))
    (h.marked_load hx)
omit hx in
theorem Arena.overhead_nn : 0 ≤ H.overhead s := by
  have ht := Rat.mul_le_mul_of_nonneg_left (h.split.below (up all)) (Rat.le_of_lt I.copy_pos)
  rw [I.graph_out h.good] at ht
  exact (show ∀ x y : Rat, y ≤ x → 0 ≤ x-y by intros; grind) _ _ ht
end Instance.TrailSystem
end ConstrainedForest
