import DebtInvoice
/-! A sharper balance on tiles of a principal path charges the internal coloring only once. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem.Palette
open Paint Kruskal BSet FG FourWay Strata Off
variable {I : Instance}  {β : Type} [DecidableEq β]
    {A : Palette I β} {H : I.TrailSystem} {d : Table I.n}
    {p : Trail I} {q : Tile I} {j k : Key I} {y : I.Point} {v : Pin I}
    {w : β → β → Rat} {L : Book I.n} {a : I.Cut → Bool} {M : Engine I}
    {U : I.Cut} {D : Gates I} {n : Nat} {r : Branch I.n} {Z : Fin 2 → I.Cut}

variable (h : A.Fits H d w) (hc : H.Placed d y) (hp : p ∈ H.G) (hq : q ∈ H.tiles d p)

theorem region_balance {s t : Prop} {b : Bool} {x z u v : β} {g e : Rat}
    (hs : b=true ↔ (s ∧ ¬t) ∨ (¬s ∧ t))
    (hx : s → x=u) (hz : t → z=v) (hm : ink u v≤g) (he : g≤e)
    (ho : b=false → ¬s → ¬t → ink x z≤e-g) :
    Route.Balance s t (ink x u) (ink z v) (ink x z-g-5*(e-g)) b := by
  constructor
  · intro hb
    have hst : s ↔ t := by grind
    refine ⟨hst,?_⟩
    by_cases ha : s
    · rw [hx ha,hz (hst.mp ha),ink_same,ink_same]; grind
    have hu := ho hb ha (mt hst.mpr ha)
    have hh := ink_nn x z
    have hv := ink_nn u v
    have h₁ := ink_tri z x v
    have h₂ := ink_tri x u v
    have h₃ := ink_tri x z u
    have h₄ := ink_tri z v u
    rw [ink_comm z x] at h₁
    rw [ink_comm v u] at h₄
    grind
  · intro hb
    refine ⟨hs.mp hb,?_,?_⟩
    · intro ha
      rw [hx ha]
      have hu := ink_tri u v z
      rw [ink_comm v z] at hu
      grind
    intro ha
    rw [hz ha]
    have hu := ink_tri x u v
    grind
end ConstrainedForest.Instance.TrailSystem.Palette
