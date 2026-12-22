import Contraction
/-! Expand connected slots and attach further vertices to the resulting
connected component. Only the retained part needs a connectivity witness. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} {C R : List (List α)} {V W : List α} {G : Graph α}

theorem Constant.label {X : BSet α} (h : Constant V X) {a : α} (ha : a ∈ V) :
    V.any X = X a := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  exact ⟨fun ⟨b,hb,k⟩ => (h a ha b hb).trans k,fun k => ⟨a,ha,k⟩⟩

theorem Joins.inflated [DecidableEq α] (hj : Joins R (contract C G))
    (hc : ∀ A ∈ R, Joins A G) : Joins R.flatten G := by
  intro X hx
  have hm : ∀ A ∈ R, InSet R.flatten A :=
    fun _ hA _ ha => List.mem_flatten.mpr ⟨_,hA,ha⟩
  have hh : ∀ A ∈ R, Constant A X :=
    fun _ hA => hc _ hA X (hx.restrict (hm _ hA))
  have he : Coherent R (contract C G) (fun A => A.any X) := by
    intro A hA B hB h
    obtain ⟨a,ha,b,hb,hab⟩ := touches_iff.mp (contract_adj.mp h).2.2.2
    change A.any X = B.any X
    rw [(hh A hA).label ha,(hh B hB).label hb]
    exact hx _ (hm A hA a ha) _ (hm B hB b hb) hab
  intro a ha b hb
  obtain ⟨A,hA,ha'⟩ := List.mem_flatten.mp ha
  obtain ⟨B,hB,hb'⟩ := List.mem_flatten.mp hb
  rw [← (hh A hA).label ha',← (hh B hB).label hb']
  exact hj _ he A hA B hB

theorem Joins.attach (h : Joins V G) (hi : InSet W V)
    (ha : ∀ a ∈ W, a ∉ V → ∃ b ∈ V, Adj G a b) : Joins W G := by
  intro X hx
  have hr : ∀ a ∈ W, ∃ b ∈ V, X a = X b := by
    intro a hw
    by_cases hv : a ∈ V
    · exact ⟨a,hv,rfl⟩
    obtain ⟨b,hb,he⟩ := ha a hw hv
    exact ⟨b,hb,hx a hw b (hi _ hb) he⟩
  intro a ha b hb
  obtain ⟨u,hu,hau⟩ := hr a ha
  obtain ⟨v,hv,hbv⟩ := hr b hb
  exact hau.trans ((h X (hx.restrict hi) u hu v hv).trans hbv.symm)
end ConstrainedForest.FG
