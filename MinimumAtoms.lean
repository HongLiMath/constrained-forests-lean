import EvenUnion
/-! Every atom of a list of width-two cuts has even incidence, including loops counted twice. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

def pattern (U : List (BSet α)) (x : α) := U.map (fun A => A x)
def away (x : α) (A : BSet α) : BSet α := fun y => A y != A x
def projectEdges {β : Type} (p : α → β) (T : Graph α) : Graph β :=
  T.map fun e => (p e.1,p e.2)

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

variable {U : List (BSet α)}
theorem pattern_eq : pattern U x = pattern U y ↔ ∀ X ∈ U, X x = X y := by
  simp [pattern,List.map_inj_left]

theorem pattern_fiber (U : List (BSet α)) (x : α) :
    (fun y => decide (pattern U y=pattern U x)) = compl (many (U.map (away x))) := by
  apply BSet.ext
  intro y
  simp only [compl,many,Bool.not_eq_true',List.any_eq_false,List.mem_map,
    decide_eq_true_iff,pattern_eq]
  constructor
  · rintro h A ⟨B,hb,rfl⟩
    simp [away,h B hb]
  · intro h B hb
    have := h (away x B) ⟨B,hb,rfl⟩
    simpa [away] using this

theorem Thick.atom (h : Thick V G) (hu : ∀ A ∈ U, width G A ≤ 2) (hx : x ∈ V) :
    incidence G (fun y => decide (pattern U y=pattern U x)) % 2 = 0 := by
  rw [pattern_fiber]
  have ht := h.union_even hx (U.map (away x)) (by
    intro A ha
    obtain ⟨B,hb,rfl⟩ := List.mem_map.mp ha
    have he : away x B = if B x then compl B else B := by
      unfold away
      funext z; cases hx' : B x <;> simp [compl]
    rw [he]
    split <;> simp_all [width_compl,compl])
  have := inc_compl G (many (U.map (away x)))
  omega

theorem image_inc {β : Type} (p : α → β) (G : Graph α) (U : BSet β) :
    incidence (projectEdges p G) U = incidence G (fun i => U (p i)) := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    change incidence ((p e.1,p e.2)::projectEdges p G) U = _
    rw [incidence,incidence,ih]

theorem image_width {β : Type} (p : α → β) (G : Graph α) (U : BSet β) :
    width (projectEdges p G) U = width G (fun i => U (p i)) := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    change width ((p e.1,p e.2)::projectEdges p G) U = _
    rw [width_cons,width_cons,ih];rfl

theorem Supported.image {β : Type} (h : Supported V G) (p : α → β) :
    Supported (V.map p) (projectEdges p G) := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact ⟨List.mem_map.mpr ⟨_,(h f hf).1,rfl⟩,List.mem_map.mpr ⟨_,(h f hf).2,rfl⟩⟩

theorem Connected.image {β : Type} (h : Connected V G) (p : α → β) :
    Connected (V.map p) (projectEdges p G) := by
  intro A ha u hu v hv
  obtain ⟨a,ha',rfl⟩ := List.mem_map.mp hu
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
  exact h (fun i => A (p i)) (fun _ he => ha _ (List.mem_map.mpr ⟨_,he,rfl⟩)) _ ha' _ hb
end ConstrainedForest.FG
