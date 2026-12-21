import CrossingComponent
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ConstrainedForest.Planar
/-! Group the splits outside one crossing component by their attaching atoms. Cutting off a group yields two strictly shorter lists. -/
namespace Splits
variable {n : Nat} {P X Y : Mask n} {s : List (Mask n)} {a t i : Fin n}
def Inside (P : Mask n) (s : List (Mask n)) (X : Mask n) (a t : Fin n) (Y : Mask n) :=
  ¬Reach P s X Y ∧ ∀ j, P j=true → ¬Common P s X j a → Y j=Y t

theorem localize (hd : ¬Reach P s X Y) (ht : P t=true) (ho : ¬Common P s X t a)
    {b : Bool} (h : ∀ j, P j=true → Y j=b → Common P s X j a) :
    Inside P s X a t Y := by
  refine ⟨hd,?_⟩
  intro j hj hn
  have h₁ := Bool.eq_not_of_ne (show Y j ≠ b from fun h' => hn (h j hj h'))
  have h₂ := Bool.eq_not_of_ne (show Y t ≠ b from fun h' => ho (h t ht h'))
  exact h₁.trans h₂.symm

theorem outer_constant (hy : Y ∈ s) (hi : P i=true) (ha : P a=true) (ht : P t=true)
    (ho : ¬Common P s X t a) (hc : Common P s X i a) (hu : ¬Inside P s X a t Y) :
    Y i=Y a := by
  by_cases hr : Reach P s X Y
  · exact hc Y hr
  obtain ⟨b,hb⟩ := compatible hy hr
  apply Classical.byContradiction
  intro h
  apply hu
  apply localize hr ht ho (b:=b)
  intro j hj he
  by_cases h₁ : Y a=b
  · exact hb j a hj ha he h₁
  have h₂ : Y i=b := by cases b <;> cases ei : Y i <;> cases ea : Y a <;> grind
  intro Z hz
  exact (hb j i hj hi he h₂ Z hz).trans (hc Z hz)

theorem separate (hn : ∀ W ∈ s, Nontrivial P W) (hd : ¬Connected P s) :
    ∃ (u v : List (Mask n)) (a t : Fin n),
      u.Sublist s ∧ v.Sublist s ∧ u.length < s.length ∧ v.length < s.length ∧
      (u++v).Perm s ∧ P a=true ∧ P t=true ∧
      ∀ i, P i=true → agrees u i a ∨ agrees v i t := by
  classical
  obtain ⟨X,hx,Y,hy,hr⟩ : ∃ X ∈ s, ∃ Y ∈ s, ¬Reach P s X Y := by
    apply Classical.byContradiction
    intro he
    exact hd (fun X hx Y hy => Classical.byContradiction (fun h => he ⟨X,hx,Y,hy,h⟩))
  obtain ⟨b,hb⟩ := compatible hy hr
  obtain ⟨a,ha,he⟩ := hn Y hy b
  obtain ⟨t,ht,htx⟩ := hn X hx (!(X a))
  have ho : ¬Common P s X t a := by
    intro hc
    have := hc X .root
    grind
  let f := fun W => decide (¬Inside P s X a t W)
  let u := s.filter f
  let v := s.filter fun W => !(f W)
  have hu (W) : W ∈ u ↔ W ∈ s ∧ ¬Inside P s X a t W := by simp [u,f]
  have hv (W) : W ∈ v ↔ W ∈ s ∧ Inside P s X a t W := by simp [v,f]
  have h₁ : X ∈ u := (hu X).mpr ⟨hx,fun h => h.1 .root⟩
  have h₂ : Y ∈ v := (hv Y).mpr ⟨hy,localize hr ht ho (b:=b)
    (fun j hj h => hb j a hj ha h he)⟩
  have hp : (u++v).Perm s := List.filter_append_perm f s
  have hl := hp.length_eq
  rw [List.length_append] at hl
  have h₃ := List.length_pos_of_mem h₁
  have h₄ := List.length_pos_of_mem h₂
  refine ⟨u,v,a,t,List.filter_sublist,List.filter_sublist,by omega,by omega,hp,ha,ht,?_⟩
  intro i hi
  by_cases hc : Common P s X i a
  · left
    intro W hw
    obtain ⟨hw,ho'⟩ := (hu W).mp hw
    exact outer_constant hw hi ha ht ho hc ho'
  right
  intro W hw
  exact ((hv W).mp hw).2.2 i hi hc
end Splits
end ConstrainedForest.Planar
