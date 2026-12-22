import GateTolls
/-! Restore the original ordering of the two ends after estimating an oriented path. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal BSet Planar Strata FG Off Paint
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {L : Book I.n} {a : I.Cut → Bool} {r : Branch I.n} {k j : Key I} {b c : Bool}
    {p : Trail I} {q : Tile I} {i : LineSeg I} {v w : Pin I} {s : I.Site} {y : I.Point}
    {x z u f : I.Vertex} {A B X U V : I.Cut} {D D' : Gates I} {τ t θ : Rat} {l : Nat}

open FourWay
variable {C : Pin I → Types} {γ : Rat} {E : Lines I} {δ : Bool} {Z : Fin 2 → I.Cut}

def transit (f : Pin I → Color 2) (u : I.Vertex → Color 2) (E : Lines I) (x z : I.Vertex) :=
  ink (u x) (f (.site x))+changes E f+ink (f (.site z)) (u z)

theorem changes_back {α : Type} (xs : List (Leg α)) (f : α → Color 2) :
    changes (backtrack xs) f=changes xs f := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rw [back_cons,changes_add,ih]
    change changes xs f+(ink (f e.y) (f e.x)+0)=ink (f e.x) (f e.y)+changes xs f
    rw [Rat.add_zero,ink_comm,Rat.add_comm]

theorem restore_ends (hg : H.green d k p=true) (hp : label (I:=I) p=some j)
    (f : Pin I → Color 2) (u : I.Vertex → Color 2)
    (he : transit f u (H.arrows d k b p) (anchor j (H.flipKey d k b j))
      (anchor j (!(H.flipKey d k b j)))≤τ) :
    transit f u (H.parts d p) j.1 j.2≤τ := by
  rw [arrows,if_pos hg,orient,flipTrail,hp] at he
  change transit f u (if H.flipKey d k b j then backtrack (H.parts d p) else H.parts d p)
    (anchor j (H.flipKey d k b j)) (anchor j (!(H.flipKey d k b j)))≤τ at he
  cases h' : H.flipKey d k b j with
  | false => rw [h'] at he;exact he
  | true =>
    rw [h',if_pos rfl,transit,changes_back] at he
    change ink (u j.2) (f (.site j.2))+_+ink (f (.site j.1)) (u j.1)≤_ at he
    rw [ink_comm (u j.2),ink_comm (f (.site j.1))] at he
    exact (show ∀ a b c v : Rat, c+b+a≤v → a+b+c≤v by intros; grind) _ _ _ _ he

theorem transit_estimate (F : Pin I → Types) (u : I.Vertex → Color 2) 
    (hw : Walk (H.Fair d) (.site x) E (.site z)) (ha : 0≤τ)
    (he : τ<1 → rs E (faults F)<1 →
      transit (tones F) u E x z=ink (u x) (u z)) :
    transit (tones F) u E x z≤ink (u x) (u z)+(6*τ+8*rs E (faults F)) := by
  have h₁ : transit (tones F) u E x z ≤ 6+2*rs E (faults F) :=
    rough_walk F hw _ _
  exact (show ∀ a b c e : Rat, 0≤a → 0≤b → 0≤c → e≤6+2*b →
    (a<1 → b<1 → e=c) → e≤c+(6*a+8*b) by
    intro a b c e _ _ _ _ hs
    by_cases hu : a<1
    · by_cases hv : b<1
      · rw [hs hu hv]; grind
      grind
    grind)
    _ _ _ _ ha (fault_sum F E) (ink_nn _ _) h₁ he
end ConstrainedForest.Instance.TrailSystem
