import IntervalCover
/-! Combine the even quotient and two directional covers for a supplied family of minimum cuts. -/
set_option autoImplicit false
namespace ConstrainedForest.Circular
open BSet FG Rect
variable {α β : Type} (V : List α) (r : α → Nat) (P : List β) (e : β → Edge α)
  (c w : β → Rat) (t : Rat) (U : List (BSet α))

def pay [DecidableEq β] (G : Graph α) (E : CircuitFinder) (x : α) :=
  let D := U.filter (fun A => decide (width G A ≤ 2))
  cover V (tourOrder V G D E x) P e c w t (D.map (away x))

variable {V r P e c w t U} {A : BSet α} {p : β} {x y z : α} {b : Bool} {W : Window}

variable {G : Graph α} {E : CircuitFinder} {B : BSet α}

def Concordant (V : List α) (A B : BSet α) :=
  ∀ x ∈ V, ∀ y ∈ V, A x ≠ A y ↔ B x ≠ B y

theorem same_charge (h : Concordant V A B) (hs : ∀ p ∈ P, (e p).1 ∈ V ∧ (e p).2 ∈ V)
    (w : β → Rat) : mass P e w A = mass P e w B := by
  apply rs_congr
  intro p hp
  have he := h _ (hs p hp).1 _ (hs p hp).2
  have hh : straddles A (e p) = straddles B (e p) := by
    apply Bool.eq_iff_iff.mpr
    simpa [straddles] using he
  rw [hh]

theorem same_stable (h : Concordant V A B) (hs : Supported V G) (ha : Stable G A) : Stable G B :=
  fun _ he => Classical.byContradiction fun hn =>
    (h _ (hs _ he).1 _ (hs _ he).2).mpr hn (ha _ he)

theorem aligned (x : α) (A : BSet α) (V : List α) : Concordant V A (away x A) := by
  intro a _ b _
  unfold away
  cases A x <;> cases A a <;> cases A b <;> decide

theorem narrow [DecidableEq β] (ha : Asinowski) (he : Hierholzer E) (ht : 0 < t)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hc : ∀ p ∈ P, 0 ≤ c p)
    (hs : ∀ p ∈ P, (e p).1 ∈ V ∧ (e p).2 ∈ V) (hx : x ∈ V)
    (hg : Thick V G) (U : List (BSet α)) :
    let S := pay V P e c w t U G E x
    (∀ p ∈ S, p ∈ P) ∧ t*rs S c ≤ 12*rs P (fun p => w p*c p) ∧
      ∀ A ∈ U, width G A ≤ 2 → Stable (S.map e) A → mass P e w A < t := by
  let D := U.filter (fun A => decide (width G A ≤ 2))
  let r := tourOrder V G D E x
  have hd : ∀ A ∈ D, width G A ≤ 2 := fun _ hh => of_decide_eq_true (List.mem_filter.mp hh).2
  have hu : ∀ B ∈ D.map (away x), ConvexOn V r B := by
    intro B hb
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hb
    exact hg.common_order he hx hd hA
  obtain ⟨h1,h2,h3⟩ := interval ha ht hw hc hs hu
  refine ⟨h1,h2,?_⟩
  intro A hA hl hh
  rw [same_charge (aligned x A V) hs]
  refine h3 _ (List.mem_map.mpr ⟨A,List.mem_filter.mpr ⟨hA,decide_eq_true hl⟩,rfl⟩)
    (same_stable (aligned x A V) ?_ hh)
  intro f hf
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
  exact hs p (h1 p hp)

#print axioms narrow
end ConstrainedForest.Circular
