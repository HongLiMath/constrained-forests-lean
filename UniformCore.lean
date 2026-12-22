import IncompatibleBound
/-! A deterministic search for a common endpoint color. It need not
recover which oriented fine child is monochromatic. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint Kruskal BSet
variable {I : Instance} {l : Nat}
def colors (l : Nat) : List (Color l) := none::(List.finRange l).map some
theorem in_colors (c : Color l) : c ∈ colors l := by
  cases c <;> simp [colors,mem_all]

variable (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (X : Fin l → I.Cut) (j : Key I)
def accepts (c : Color l) := (H.starts d).all fun k =>
  !decide (H.identified d k j) || hue X k.1 == c || hue X k.2 == c
def chosenColor := ((colors l).find? (H.accepts d X j)).getD none
def uniformPlan : Palette I (Color l) where
  terminal := hue X
  outer := M.paint H.P (H.exterior d) X
  inner := fun j _ => H.chosenColor d X j
  force := fun _ => false
  miss := fun _ _ => false

def Monochrome := ∀ j ∈ H.retained d, ∃ c : Color l,
  ∀ k ∈ H.starts d, H.identified d k j → hue X k.1 = c ∨ hue X k.2 = c
def conflictCheck := I.conflictRows ((H.uniformPlan d M X).original H d none)
def pairCheck (Y : Fin 2 → I.Cut) := I.tripleRows ((H.uniformPlan d M Y).original H d none)

variable {H d M X j}
theorem accepts_iff {c : Color l} : H.accepts d X j c = true ↔
    ∀ k ∈ H.starts d, H.identified d k j → hue X k.1 = c ∨ hue X k.2 = c := by
  rw [accepts,List.all_eq_true]
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,beq_iff_eq]
  grind
theorem Monochrome.chosen (hm : H.Monochrome d X) (hj : j ∈ H.retained d) :
    H.accepts d X j (H.chosenColor d X j) = true := by
  obtain ⟨c,hc⟩ := hm j hj
  unfold chosenColor
  cases he : (colors l).find? (H.accepts d X j) with
  | none => exact False.elim (List.find?_eq_none.mp he c (in_colors c) (accepts_iff.mpr hc))
  | some r => exact List.find?_some he

theorem Monochrome.pure (hm : H.Monochrome d X) (hr : H.Ready M) :
    (H.uniformPlan d M X).Pure H d := by
  refine ⟨fun _ ha => M.paint_fixed _ _ _ hr.solve.cut ha,fun _ _ => ⟨_,rfl⟩,?_,
    fun _ => rfl, fun _ _ => rfl⟩
  intro j hj k hk hi
  exact ⟨H.chosenColor d X j,rfl,accepts_iff.mp (hm.chosen hj) k hk hi⟩

theorem Arena.conflict_check {s : I.Site} (h : H.Arena d M s) (hx : H.Marking d M X)
    (hm : H.Monochrome d X) (ht : I.Tested s.y (H.conflictCheck d M X))
    (hr : ∀ i, I.f (X i) = true) :
    H.incompatible d M X ≤ 52*H.surpluses d M X + 5*H.overhead s :=
  h.incompatible hx rfl rfl (hm.pure h.ready) ht hr
end ConstrainedForest.Instance.TrailSystem
