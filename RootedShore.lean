import BridgeGeometry
/-! Orient each fundamental cut away from an arbitrary vertex, with all labels supported on the tree. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

def rooted [DecidableEq α] (x : α) (A : BSet α) : BSet α :=
  fun y => decide (y ∈ V) && (A y != A x)
def side [DecidableEq α] (T : Graph α) (x : α) (e : Edge α) :=
  rooted V x (shore V T e)

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

theorem rooted_true [DecidableEq α] : rooted V x X y=true ↔ y ∈ V ∧ X y ≠ X x := by
  simp [rooted]
theorem rooted_on [DecidableEq α] (hy : y ∈ V) (X : BSet α) (x : α) :
    rooted V x X y=(X y != X x) := by simp [rooted,hy]

theorem Bridge.root [DecidableEq α] (h : Bridge T e X) (hs : Supported V T) (x : α) :
    Bridge T e (rooted V x X) := by
  refine ⟨h.edge,?_,?_⟩
  · rw [rooted_on (hs _ h.edge).1,rooted_on (hs _ h.edge).2]
    intro hh
    exact ((parity_eq _ _ _ _).mp hh).mp h.crosses rfl
  · intro i hi hn
    rw [rooted_on (hs _ hi).1,rooted_on (hs _ hi).2,h.others _ hi hn]

variable [DecidableEq α]
namespace Tree
variable (h : Tree V T)
include h

theorem side_cut (he : e ∈ T) (x : α) : Bridge T e (side V T x e) :=
  (h.fundamental he).root h.support x

theorem laminar (he : e ∈ T) (hf : f ∈ T) (hx : x ∈ V) :
    sub (side V T x e) (side V T x f) ∨ sub (side V T x f) (side V T x e) ∨
      disj (side V T x e) (side V T x f) :=
  (h.side_cut he x).laminar (h.side_cut hf x) h.connected h.support hx
    (by simp [side,rooted]) (by simp [side,rooted])
    (fun _ ha => (rooted_true.mp ha).1) (fun _ ha => (rooted_true.mp ha).1)

theorem along (he : e ∈ T) (hf : f ∈ T) (hx : x ∈ V) (hy : y ∈ V)
    (h1 : straddles (shore V T e) (x,y) = true) (h2 : straddles (shore V T f) (x,y) = true) :
    sub (side V T x e) (side V T x f) ∨ sub (side V T x f) (side V T x e) := by
  rcases h.laminar he hf hx with h|h|h
  · exact .inl h
  · exact .inr h
  · have he' : side V T x e y = true :=
      rooted_true.mpr ⟨hy,Ne.symm (straddles_eq.mp h1)⟩
    have hf' : side V T x f y = true :=
      rooted_true.mpr ⟨hy,Ne.symm (straddles_eq.mp h2)⟩
    exact False.elim (Bool.noConfusion (hf'.symm.trans (h _ he')))
end Tree
end ConstrainedForest.FG
