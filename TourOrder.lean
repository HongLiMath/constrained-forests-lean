import TourSteps
/-! A concrete common order for all listed minimum cuts from an Euler circuit of the quotient. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

def spot [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | a::bs => if x=a then 0 else spot x bs+1

def ConvexOn (r : α → Nat) (A : BSet α) :=
  ∀ i ∈ V, ∀ j ∈ V, ∀ k ∈ V, r i ≤ r j → r j ≤ r k → A i=true → A k=true → A j=true

def tourOrder (U : List (BSet α)) (E : CircuitFinder) (x : α) :=
  let p := pattern U
  let vs := E (V.map p) (projectEdges p G) (p x)
  fun y => spot (p y) (p x::vs)

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

variable {U : List (BSet α)}
theorem spot_mem [DecidableEq α] {bs : List α} (hb : x ∈ bs) : bs[spot x bs]?=some x := by
  induction bs with
  | nil => contradiction
  | cons a bs ih =>
    rw [spot]
    split
    · subst a;rfl
    · exact ih ((List.mem_cons.mp hb).resolve_left (by first | assumption | grind))

theorem Thick.common_order {E : CircuitFinder} (h : Thick V G) (he : Hierholzer E)
    (hx : x ∈ V) (hu : ∀ A ∈ U, width G A ≤ 2) (ha : X ∈ U) :
    ConvexOn V (tourOrder V G U E x) (away x X) := by
  let p := pattern U
  let b := p x
  let bs := E (V.map p) (projectEdges p G) b
  obtain ⟨hv,hw⟩ := h.tour he hx hu
  obtain ⟨A,hp,hm⟩ := hw X ha
  have ht : width (steps b (b::bs)) A ≤ 2 := by
    rw [steps,width_cons]
    change ((A b != A b).toNat+width (steps b bs) A) ≤ _
    have hd : width (steps b bs) A ≤ 2 := Nat.le_trans (Nat.le_of_eq hm) (hu _ ha)
    simpa using hd
  intro i hi j hj k hk h1 h2 h3 h4
  have hu' := three_hops (spot_mem (hv i hi)) (spot_mem (hv j hj)) (spot_mem (hv k hk))
    h1 h2 b A
  have hu'' := Nat.le_trans hu' ht
  change crossed A (p x) (p i) + crossed A (p i) (p j) + crossed A (p j) (p k) ≤ 2 at hu''
  unfold crossed p at hu''
  simp only [hp] at hu''
  unfold away at *
  cases a : X x <;> cases c : X i <;> cases l : X j <;> cases g : X k <;>
    simp_all [Bool.toNat]

#print axioms Thick.common_order
end ConstrainedForest.FG
