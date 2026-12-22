import CrossingBoxes
/-! The 12-fold interval covering guarantee with an arbitrary list of labeled priced links. -/
set_option autoImplicit false
namespace ConstrainedForest.Circular
open BSet FG Rect
variable {α β : Type} (V : List α) (r : α → Nat) (P : List β) (e : β → Edge α)
  (c w : β → Rat) (t : Rat) (U : List (BSet α))

def sidePlan [DecidableEq β] (b : Bool) :=
  let D := U.filter (fun A => decide (t ≤ 2*weight V r P e w b A))
  solve P (horiz r e b) (vert V r e b) c (D.map (box V r b)) (size V r)
def cover [DecidableEq β] :=
  sidePlan V r P e c w t U true ++ sidePlan V r P e c w t U false

variable {V r P e c w t U} {A : BSet α} {p : β} {x y z : α} {b : Bool} {W : Window}

variable [DecidableEq β] (ha : Asinowski) (ht : 0 < t)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hc : ∀ p ∈ P, 0 ≤ c p)
    (hs : ∀ p ∈ P, (e p).1 ∈ V ∧ (e p).2 ∈ V) (hu : ∀ A ∈ U, ConvexOn V r A)
include ha ht hw hc hs hu

theorem directional (b : Bool) :
    let S := sidePlan V r P e c w t U b
    (∀ p ∈ S, p ∈ P) ∧ t*rs S c ≤ 6*rs P (fun p => w p*c p) ∧
      ∀ A ∈ U, Stable (S.map e) A → 2*weight V r P e w b A < t := by
  let D := U.filter (fun A => decide (t ≤ 2*weight V r P e w b A))
  let R := D.map (box V r b)
  have hr : ∀ B ∈ R, B.right ≤ size V r := by
    intro B hb
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hb
    exact (bounds (hu _ (List.mem_filter.mp hA).1)).1
  obtain ⟨h1,h2,h3⟩ := Rect.scaled ha ht hw hc (x:=horiz r e b) (y:=vert V r e b)
    (fun _ hp => coord_bound r (hs _ hp) b) hr (by
      intro B hb
      obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hb
      exact of_decide_eq_true (List.mem_filter.mp hA).2)
  refine ⟨h1,h3,?_⟩
  intro A hA h
  apply Rat.not_le.mp
  intro he
  obtain ⟨p,hp,hp'⟩ := h2 _ (List.mem_map.mpr ⟨A,List.mem_filter.mpr
    ⟨hA,decide_eq_true he⟩,rfl⟩)
  exact sound (b:=b) (hu _ hA) (hs _ (h1 _ hp)) hp' (h _ (List.mem_map.mpr ⟨p,hp,rfl⟩))

theorem interval :
    let S := cover V r P e c w t U
    (∀ p ∈ S, p ∈ P) ∧ t*rs S c ≤ 12*rs P (fun p => w p*c p) ∧
      ∀ A ∈ U, Stable (S.map e) A → mass P e w A < t := by
  obtain ⟨h1,h2,h3⟩ := directional ha ht hw hc hs hu true
  obtain ⟨k1,k2,k3⟩ := directional ha ht hw hc hs hu false
  refine ⟨fun _ hp => (List.mem_append.mp hp).elim (h1 _) (k1 _),?_,?_⟩
  · rw [cover,rs_append]
    exact (show ∀ a b c t : Rat, t*a ≤ 6*c → t*b ≤ 6*c → t*(a+b) ≤ 12*c
      by intros;grind) _ _ _ _ h2 k2
  · intro A hA hh
    rw [cover,List.map_append] at hh
    rw [loads (hu _ hA) hs]
    exact (show ∀ a b t : Rat, 2*a < t → 2*b < t → a+b < t by intros;grind)
      _ _ _ (h3 _ hA (hh.subset (fun _ hp => List.mem_append.mpr (.inl hp))))
        (k3 _ hA (hh.subset (fun _ hp => List.mem_append.mpr (.inr hp))))

#print axioms interval
end ConstrainedForest.Circular
