import LocalDemand
import BundleWeights
/-! A cycle class is the common list of purchases crossing the fundamental cut. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

variable [DecidableEq α]

def code (T S : Graph α) (i : Edge α) := S.map (straddles (shore V T i))
def sameTone (T : Graph α) (d : BSet α → Bool) (i j : Edge α) :=
  d (mixCut (shore V T i) (shore V T j))=false
instance (T : Graph α) (d : BSet α → Bool) (i j : Edge α) :
    Decidable (sameTone V T d i j) := by unfold sameTone;infer_instance
def AtMost (T S C : Graph α) (d : BSet α → Bool) (q : Nat) :=
  ∀ u (D : Graph α), (∀ i ∈ D, i ∈ C ∧ code V T S i=u) →
    D.Pairwise (fun i j => ¬sameTone V T d i j) → D.length ≤ q
structure Palette (T S C : Graph α) (d : BSet α → Bool) (q : Nat) : Prop where
  tree : Tree V T
  buy : Supported V S
  requirement : LocalDemand V d
  space : ∀ i ∈ C, i ∈ T
  hit : ∀ i ∈ C, ∃ a ∈ S, straddles (shore V T i) a=true
  few : AtMost V T S C d q

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

variable {Z : BSet α} {d : BSet α → Bool} {i j k a : Edge α}

variable {C D : Graph α} {p : Edge α → Rat} {q : Nat} {u : List Bool}

theorem code_iff : code V T S i=code V T S j ↔
    ∀ a ∈ S, straddles (shore V T i) a=straddles (shore V T j) a := by
  simp [code,List.map_inj_left]

theorem code_iff_stable : code V T S i=code V T S j ↔
    Stable S (mixCut (shore V T i) (shore V T j)) := by
  rw [code_iff]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  exact ⟨fun h => (parity_eq _ _ _ _).mpr (by rw [← straddles_eq,← straddles_eq,h]),
    fun h => Bool.eq_iff_iff.mpr (by rw [straddles_eq,straddles_eq];exact (parity_eq _ _ _ _).mp h)⟩

theorem sameTone.self (h : LocalDemand V d) (i : Edge α) : sameTone V T d i i := by
  unfold sameTone
  rw [mix_same,h.toProper.empty]

theorem sameTone.symm (h : sameTone V T d i j) : sameTone V T d j i := by
  unfold sameTone at *
  rw [mix_comm,h]

namespace Palette
variable (h : Palette V T S C d q)
include h

theorem path (hi : i ∈ C)
    (he : code V T S i=code V T S j) (hf : code V T S i=code V T S k) :
    ∃ x ∈ V, ∃ y ∈ V, straddles (shore V T i) (x,y)=true ∧
      straddles (shore V T j) (x,y)=true ∧ straddles (shore V T k) (x,y)=true := by
  obtain ⟨a,ha,hh⟩ := h.hit _ hi
  exact ⟨_,(h.buy _ ha).1,_,(h.buy _ ha).2,hh,((code_iff.mp he) _ ha).symm.trans hh,
    ((code_iff.mp hf) _ ha).symm.trans hh⟩

theorem transitive (hi : i ∈ C) (hj : j ∈ C) (hk : k ∈ C)
    (he : code V T S i=code V T S j) (hf : code V T S i=code V T S k)
    (h1 : sameTone V T d i j) (h2 : sameTone V T d j k) : sameTone V T d i k := by
  obtain ⟨x,hx,y,hy,hi',hj',hk'⟩ := h.path hi he hf
  have p := h.requirement
  unfold sameTone at *
  rw [p.two _ _ x] at h1 h2 ⊢
  exact chain_zero p.toProper
    (h.tree.along (h.space _ hi) (h.space _ hj) hx hy hi' hj')
    (h.tree.along (h.space _ hj) (h.space _ hk) hx hy hj' hk')
    (h.tree.along (h.space _ hi) (h.space _ hk) hx hy hi' hk') h1 h2
end Palette
end ConstrainedForest.FG
