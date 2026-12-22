import TwoRounds
/-! Compatibility of two tree cuts. Off the side containing the second edge its label is constant. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

theorem Bridge.fixed (h : Bridge T e X) (g : Bridge T f Y) (hc : Connected V T)
    (hs : Supported V T) (hd : e ≠ f) (hz : z ∈ V) (hn : X z ≠ X f.1) :
    Y z=Y e.1 := by
  let A := fun v => (X v != X f.1) && (Y v != Y e.1)
  have ha : Stable T A := by
    intro i hi
    by_cases he : i=e
    · subst i
      simp [A,g.others _ h.edge hd]
    by_cases hf : i=f
    · subst i
      simp [A,h.others _ g.edge (Ne.symm hd)]
    simp [A,h.others _ hi he,g.others _ hi hf]
  have hh := hc _ ha z hz _ (hs _ g.edge).1
  simpa [A,hn] using hh

theorem Bridge.laminar (h : Bridge T e X) (g : Bridge T f Y) (hc : Connected V T)
    (hs : Supported V T) (hx : x ∈ V) (h1 : X x=false) (h2 : Y x=false)
    (ha : ∀ a, X a=true → a ∈ V) (hb : ∀ a, Y a=true → a ∈ V) :
    sub X Y ∨ sub Y X ∨ disj X Y := by
  by_cases he : e=f
  · subst f
    exact .inl (fun a hu => by
      have := h.agree g hc hx (ha _ hu)
      simpa [h1,h2,hu] using this)
  by_cases hh : ∃ z, X z=true ∧ Y z=true
  · obtain ⟨z,hz,hz'⟩ := hh
    cases hf : X f.1 with
    | false =>
      have hp := h.fixed g hc hs he (ha _ hz) (by rw [hf,hz];decide)
      exact .inl (fun a hu => (h.fixed g hc hs he (ha _ hu)
        (by rw [hf,hu];decide)).trans (hp.symm.trans hz'))
    | true =>
      have hp := h.fixed g hc hs he hx (by rw [hf,h1];decide)
      refine .inr (.inl ?_)
      intro a hu
      cases hv : X a with
      | true => rfl
      | false =>
        have ht := h.fixed g hc hs he (hb _ hu) (by rw [hf,hv];decide)
        rw [← hp,h2] at ht
        simp [hu] at ht
  · exact .inr (.inr (fun _ hu => Bool.eq_false_iff.mpr fun hv => hh ⟨_,hu,hv⟩))
end ConstrainedForest.FG
