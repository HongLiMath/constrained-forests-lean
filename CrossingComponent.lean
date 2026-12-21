import Subpolygons
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ConstrainedForest.Planar
/-! The graph whose vertices are splits and whose edges join crossing pairs. No distinguished orientation of a split is required. -/
namespace Splits
variable {n : Nat} {P X Y Z : Mask n} {s : List (Mask n)}

def Nontrivial (P X : Mask n) := ∀ b, ∃ i, P i=true ∧ X i=b
def Cross (P X Y : Mask n) := ∀ b c, ∃ i, P i=true ∧ X i=b ∧ Y i=c
inductive Reach (P : Mask n) (s : List (Mask n)) (X : Mask n) : Mask n → Prop where
  | root : Reach P s X X
  | step {Y Z} : Reach P s X Y → Z ∈ s → Cross P Y Z → Reach P s X Z
def Connected (P : Mask n) (s : List (Mask n)) :=
  ∀ X ∈ s, ∀ Y ∈ s, Reach P s X Y

def Common (P : Mask n) (s : List (Mask n)) (X : Mask n) (i j : Fin n) :=
  ∀ Y, Reach P s X Y → Y i=Y j

theorem Reach.mem (h : Reach P s X Y) (hx : X ∈ s) : Y ∈ s := by
  cases h with
  | root => exact hx
  | step _ hz _ => exact hz

theorem Cross.symm (h : Cross P X Y) : Cross P Y X := by
  intro b c
  obtain ⟨i,hi,hx,hy⟩ := h c b
  exact ⟨i,hi,hy,hx⟩

def Uniform (P X Y : Mask n) (b : Bool) :=
  ∃ c, ∀ i, P i=true → Y i=b → X i=c

theorem side (h : ¬Cross P X Y) : ∃ b, Uniform P X Y b := by
  apply Classical.byContradiction
  intro he
  apply h
  intro b c
  apply Classical.byContradiction
  intro hh
  refine he ⟨c,!b,?_⟩
  intro i hi hc
  exact Bool.eq_not_of_ne (fun hx => hh ⟨i,hi,hx,hc⟩)

theorem sameSide {b c : Bool} (h : Cross P X Z)
    (hx : Uniform P X Y b) (hz : Uniform P Z Y c) : b=c := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hz
  obtain ⟨i,hi,hx,hz⟩ := h (!u) (!v)
  have hb : Y i ≠ b := by intro he; have := hu i hi he; grind
  have hc : Y i ≠ c := by intro he; have := hv i hi he; grind
  exact (Bool.eq_not_of_ne (Ne.symm hb)).trans (Bool.eq_not_of_ne (Ne.symm hc)).symm

theorem compatible (hy : Y ∈ s) (hd : ¬Reach P s X Y) :
    ∃ b, ∀ i j, P i=true → P j=true → Y i=b → Y j=b → Common P s X i j := by
  have keep : ∀ W, Reach P s X W → ∃ b, Uniform P W Y b :=
    fun _ hw => side (fun e => hd (.step hw hy e))
  obtain ⟨b,hb⟩ := keep X .root
  have hu : ∀ W, Reach P s X W → Uniform P W Y b := by
    intro W hw
    induction hw with
    | root => exact hb
    | @step U V h _ hc ih =>
      obtain ⟨c,ht⟩ := keep V (.step h ‹V ∈ s› hc)
      rw [sameSide hc ih ht]
      exact ht
  refine ⟨b,?_⟩
  intro i j hi hj h1 h2 W hw
  obtain ⟨c,hc⟩ := hu W hw
  exact (hc i hi h1).trans (hc j hj h2).symm
end Splits
end ConstrainedForest.Planar
