import CutRemoval
/-! A criterion for simultaneous deletion. One bridge is free, or a protected pair of vertices forces a second bridge with a free symmetric difference. -/
set_option autoImplicit false
namespace ConstrainedForest.FG.Exchange
open BSet
variable {α : Type} {V : List α} {T D S : Graph α} {X Y U Z : BSet α}
    {e f a : Edge α} {p : BSet α → Bool} {H : BSet α → Prop}

def Removable (V : List α) (T D : Graph α) (H : BSet α → Prop) (p : BSet α → Bool)
    (e : Edge α) : Prop :=
  ∃ U, Bridge T e U ∧ ((H U ∧ p U=false) ∨
    ∃ x ∈ V, ∃ y ∈ V, U x≠U y ∧ (∀ Z, H Z → Z x=Z y) ∧
      ∀ f ∈ D, f≠e → ∃ Y, Bridge T f Y ∧
        (Y x≠Y y → H (mixCut U Y) ∧ p (mixCut U Y)=false))

variable [DecidableEq α]
theorem companion (h : Tree V T) (hu : Bridge T e U)
    (he : X e.1 ≠ X e.2) {x y : α} (hx : x ∈ V) (hy : y ∈ V)
    (h1 : U x≠U y) (h2 : X x=X y) :
    ∃ f ∈ T, X f.1≠X f.2 ∧ f≠e ∧ ∀ Y, Bridge T f Y → Y x≠Y y := by
  have hn : mixCut X U x≠mixCut X U y := by
    exact fun h' => (parity_eq _ _ _ _).mp h' |>.mpr h1 <| h2
  obtain ⟨f,hf,hc,ha⟩ := h.barrier hx hy hn
  have hd : f≠e := by
    rintro rfl
    exact hc ((parity_eq _ _ _ _).mpr (iff_of_true he hu.crosses))
  have hw : X f.1≠X f.2 := fun h' =>
    hc ((parity_eq _ _ _ _).mpr (iff_of_false (fun g => g h') (fun g => g (hu.others f hf hd))))
  exact ⟨_,hf,hw,hd,fun _ hb => ((h.fundamental hf).agree hb h.connected hx hy).mp ha⟩

theorem simultaneous (h : Tree V T) (hp : LocalDemand V p) (hh : Closed H)
    (hr : ∀ e ∈ D, Removable V T D H p e)
    (hx : H X) (hs : ∀ i ∈ T, X i.1 ≠ X i.2 → i ∈ D) : p X=false := by
  apply reduce h hp hh _ hx hs
  intro Z hZ hz e he hc
  obtain ⟨U,hu,ha|⟨x,hx',y,hy',hn,hh',hm⟩⟩ := hr e (hz _ he hc)
  · exact ⟨U,ha.1,ha.2,fun i hi h' => hu.others _ hi (fun ht => hc (ht ▸ h')),hu.crosses⟩
  obtain ⟨f,hf,hc',hd,hw⟩ := companion h hu hc hx' hy' hn (hh' Z hZ)
  obtain ⟨Y,hY,ht⟩ := hm f (hz _ hf hc') hd
  obtain ⟨hp',hz'⟩ := ht (hw _ hY)
  refine ⟨mixCut U Y,hp',hz',?_,?_⟩
  · intro i hi h'
    unfold mixCut
    rw [hu.others _ hi (fun ht => hc (ht ▸ h')),hY.others _ hi (fun ht => hc' (ht ▸ h'))]
  · intro h'
    exact (parity_eq _ _ _ _).mp h' |>.mp hu.crosses <| hY.others _ he (Ne.symm hd)
#print axioms simultaneous
end ConstrainedForest.FG.Exchange
