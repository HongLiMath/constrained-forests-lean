import BothInputs
/-! Substitution of a family of partitions into a partition, with both cardinality bounds. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

variable {F : Mask n → List (Mask n)}
namespace Division
variable (h : Division P V)
include h

theorem bound : V.length ≤ n := by
  have he : rs V (fun _ => 1) ≤ rs V mass := by
    apply rs_mono
    intro A ha
    obtain ⟨_,hx⟩ := h.live _ ha
    exact mass_positive hx
  rw [rs_const,Rat.mul_one,h.sum_mass,mass_card,Rat.natCast_le_natCast] at he
  exact Nat.le_trans he (card_le_n _)

theorem witness (hp : Live P) : ∃ A, A ∈ V := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨A,ha,_⟩ := h.covers x hx
  exact ⟨A,ha⟩

theorem outer_owner (hf : ∀ A ∈ V, Division A (F A)) (ha : A ∈ V) (hb : B ∈ V)
    (hc : C ∈ F A) (hd : C ∈ F B) : A=B := by
  obtain ⟨x,hx⟩ := (hf _ ha).live _ hc
  exact h.separate _ ha _ hb x ((hf _ ha).below _ hc x hx) ((hf _ hb).below _ hd x hx)

theorem bind (hf : ∀ A ∈ V, Division A (F A)) : Division P (V.flatMap F) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_flatMap]
    refine ⟨fun _ ha => (hf _ ha).unique,?_⟩
    apply List.Pairwise.imp_of_mem _ h.unique
    intro A B ha hb hn C hc D hd he
    subst D
    exact hn (h.outer_owner hf ha hb hc hd)
  · intro C hc
    obtain ⟨A,ha,hc'⟩ := List.mem_flatMap.mp hc
    exact (hf _ ha).live _ hc'
  · intro C hc
    obtain ⟨A,ha,hc'⟩ := List.mem_flatMap.mp hc
    exact sub_trans ((hf _ ha).below _ hc') (h.below _ ha)
  · intro x hx
    obtain ⟨A,ha,hx'⟩ := h.covers _ hx
    obtain ⟨C,hc,he⟩ := (hf _ ha).covers _ hx'
    exact ⟨C,List.mem_flatMap.mpr ⟨_,ha,hc⟩,he⟩
  · intro C hc D hd x hx hy
    obtain ⟨A,ha,hc'⟩ := List.mem_flatMap.mp hc
    obtain ⟨B,hb,hd'⟩ := List.mem_flatMap.mp hd
    have he := h.separate _ ha _ hb x ((hf _ ha).below _ hc' x hx) ((hf _ hb).below _ hd' x hy)
    subst B
    exact (hf _ ha).separate _ hc' _ hd' x hx hy
end Division

theorem singleton_division (h : Live P) : Division P [P] :=
  ⟨by simp,by simpa using h,by simp [sub_refl],fun _ hx => ⟨P,by simp,hx⟩,by simp⟩
end ConstrainedForest.Strata
