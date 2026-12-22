import Layout
/-! Form one merger by taking the diameter and partitioning its
block into maximal strict subballs. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open Planar BSet Kruskal
variable {n : Nat} {P B A : Mask n} {u : Table n} {t : Rat} {x y : Fin n}

def span (B : Mask n) (u : Table n) :=
  ((argmin (fun e => -u e.1 e.2) (combinations B)).map fun e => u e.1 e.2).getD 0

theorem span_spec (u : Table n) (h : Live B) :
    (∃ x y, B x = true ∧ B y = true ∧ u x y = span B u) ∧
    ∀ x y, B x = true → B y = true → u x y ≤ span B u := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨⟨x,y⟩,he⟩ := argmin_exists (w:=fun e => -u e.1 e.2)
    (show ∃ e, e ∈ combinations B from ⟨(a,a),mem_combinations.mpr ⟨ha,ha⟩⟩)
  obtain ⟨hm,hn⟩ := argmin_spec he
  obtain ⟨hx,hy⟩ := mem_combinations.mp hm
  simp only [span,he,Option.map_some,Option.getD_some]
  refine ⟨⟨x,y,hx,hy,rfl⟩,?_⟩
  intro a b ha hb
  have hw : -u x y ≤ -u a b := hn (a,b) (mem_combinations.mpr ⟨ha,hb⟩)
  grind

def ball (B : Mask n) (u : Table n) (t : Rat) (x : Fin n) : Mask n :=
  tab fun y => B y && decide (u x y < t)

def balls (B : Mask n) (u : Table n) (t : Rat) :=
  Near.uniq (((List.finRange n).filter B).map (ball B u t))

def pivot (B : Mask n) (u : Table n) : Branch n :=
  ⟨B,balls B u (span B u),span B u⟩

@[simp] theorem in_ball : ball B u t x y = true ↔ B y = true ∧ u x y < t := by simp [ball]
theorem mem_balls : A ∈ balls B u t ↔ ∃ x, B x = true ∧ ball B u t x = A := by
  simp [balls,mem_all]

variable (h : UltraOn P u) (hs : sub B P)
include h hs
theorem ball_eq (hx : B x = true) (hy : B y = true) (he : u x y < t) :
    ball B u t x = ball B u t y := by
  apply BSet.ext
  intro z
  rw [in_ball,in_ball]
  have he' := he
  rw [h.symm (hs _ hx) (hs _ hy)] at he'
  exact ⟨fun ⟨hz,hw⟩ => ⟨hz,h.via (hs _ hy) (hs _ hx) (hs _ hz) he' hw⟩,
    fun ⟨hz,hw⟩ => ⟨hz,h.via (hs _ hx) (hs _ hy) (hs _ hz) he hw⟩⟩

theorem centered (ha : A ∈ balls B u t) (hx : A x = true) :
    B x = true ∧ ball B u t x = A := by
  obtain ⟨a,ha',rfl⟩ := mem_balls.mp ha
  obtain ⟨hx',he⟩ := in_ball.mp hx
  exact ⟨hx',(ball_eq h hs ha' hx' he).symm⟩

theorem division_balls (ht : 0 < t) : Division B (balls B u t) := by
  refine ⟨Near.uniq_nodup _,?_,?_,?_,?_⟩
  · intro A ha
    obtain ⟨x,hx,rfl⟩ := mem_balls.mp ha
    exact ⟨x,in_ball.mpr ⟨hx,by rw [h.diag _ (hs _ hx)]; exact ht⟩⟩
  · intro A ha x hx
    exact (centered h hs ha hx).1
  · intro x hx
    exact ⟨_,mem_balls.mpr ⟨x,hx,rfl⟩,in_ball.mpr ⟨hx,by rw [h.diag _ (hs _ hx)]; exact ht⟩⟩
  · intro A ha C hc x hx hy
    exact (centered h hs ha hx).2.symm.trans (centered h hs hc hy).2

theorem strict_ball (ha : A ∈ balls B u t) (hx : A x = true) (hy : A y = true) :
    u x y < t := by
  rw [← (centered h hs ha hx).2] at hy
  exact (in_ball.mp hy).2

theorem pivot_spec (hb : Live B) (hp : 0 < span B u) :
    (pivot B u).Legal ∧ Exact u (pivot B u) := by
  obtain ⟨⟨a,b,ha,hb',he⟩,hm⟩ := span_spec u hb
  have hd := division_balls h hs hp
  refine ⟨⟨hd,hd.arity ha hb' ?_⟩,⟨⟨hp,hm,?_⟩,?_⟩⟩
  · intro A hA hx hy
    exact Rat.not_lt.mpr (by rw [he]; exact Rat.le_refl) (strict_ball h hs hA hx hy)
  · intro A hA C hC hn x y hx hy
    obtain ⟨hx',ex⟩ := centered h hs hA hx
    obtain ⟨hy',ey⟩ := centered h hs hC hy
    exact Rat.le_antisymm (hm _ _ hx' hy') (Rat.not_lt.mp fun ht =>
      hn (ex.symm.trans ((ball_eq h hs hx' hy' ht).trans ey)))
  · exact fun _ ha _ _ hx hy => strict_ball h hs ha hx hy

theorem span_zero (hb : Live B) (hp : ¬0 < span B u) : ZeroOn u B := by
  exact fun x y hx hy => Rat.le_antisymm
    (Rat.le_trans ((span_spec u hb).2 x y hx hy) (Rat.not_lt.mp hp))
    (h.nn _ _ (hs _ hx) (hs _ hy))
end ConstrainedForest.Strata
