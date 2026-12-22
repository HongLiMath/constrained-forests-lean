import PaintFit
/-! The menu version of the three-part test. All comparisons on internal rules are upper bounds. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (X : Fin 2 → I.Cut) (j : Key I) (f : Pin I → Color 2)

variable {H d M X j f} {k g : Key I} {p : Trail I} {s : I.Site} {y : I.Point}
    {c : Color 2} {z : ConstrainedForest.Links I.n} {Y : Fin 2 → I.Cut}
    {U V A B : I.Cut} {x r : I.Vertex} {u v b : Rat}

theorem paint_nn (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (X : Fin 2 → I.Cut) (j : Key I) : 0 ≤ H.paintPrice d M X j :=
  H.pigment_nn _ _ _ _

theorem Arena.palette_check (h : H.Arena d M s) (hx : H.Marking d M X)
    (ht : I.Tested s.y (H.checkInk d M X))
    (h0 : I.f (X 0)=true) (h1 : I.f (X 1)=true) (h2 : I.f (cup (X 0) (X 1))=true) :
    4 ≤ H.onColors d M X ink + 10*(H.surpluses d M X+H.paintTotal d M X)+H.overhead s := by
  have ha : (H.cheapPaint d M X).Fits H d ink := fits_dye h.ready _ _
  have hh := h.partition hx rfl ha ht h0 h1 h2
  have hb := h.first hx (A:=H.cheapPaint d M X) rfl
  have he : (H.cheapPaint d M X).B₂ H d + (H.cheapPaint d M X).B₃ H d +
      (H.cheapPaint d M X).B₄ H d=H.paintTotal d M X :=
    paint_identity (H.brushChoice d M X)
  unfold Palette.error at hh
  exact (show ∀ x a b c e u t r : Rat, 4 ≤ x+10*(a+b+c+e)+r →
    a ≤ u → b+c+e=t → 4 ≤ x+10*(u+t)+r by intros;grind)
    _ _ _ _ _ _ _ _ hh hb he

theorem no_miss (he : f (.site k.1)=hue X k.1)
    (hh : f (.site k.2)=hue X k.2) : missesHue X f k=false := by
  simp only [missesHue,he,hh,ink_same,Rat.add_zero,decide_eq_false_iff_not]
  exact Rat.not_lt.mpr (ink_nn _ _)

theorem solid_miss (he : hue X k.1=c ∨ hue X k.2=c) :
    missesHue X (fun _ => c) k=false := by
  unfold missesHue
  rcases he with rfl|rfl
  · rw [ink_same,Rat.zero_add,ink_comm]
    exact decide_eq_false Rat.lt_irrefl
  · rw [ink_same,Rat.add_zero]
    exact decide_eq_false Rat.lt_irrefl

#print axioms Arena.palette_check
end ConstrainedForest.Instance.TrailSystem
