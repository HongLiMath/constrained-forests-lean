import VetoMargin
/-! Conditional expectations preserve the saving after conflicts and separate cancellations. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
open FG
variable {α β γ : Type} {X Y : List α} {i k : α} {q : γ}
    {m : Law β} {r : α → Law β} {ρ : Rat} {s : α → Option β}

namespace Offers
variable [DecidableEq α] {A : Offers α β γ}
    (hd : A.slots.Nodup) (hv : ∀ i ∈ A.slots, (r i).Valid) (hp : 0<ρ) (hu : ρ<1)
include hd hv

include hp hu
theorem selected :
    Draw A.slots (fun k => thin ρ (r k)) (A.decideAll ρ r) ∧
    rs A.slots (fun i => offValue (A.fee i) (A.decideAll ρ r i))-
    rs A.slots (fun i => rs (A.saved (A.decideAll ρ r) i) A.value) ≤
    A.score (fun i => thin ρ (r i)) := by
  obtain ⟨he,hs⟩ := (affine hd).choose none (fun i hi => (hv i hi).thin_ok hp hu)
  rw [fixed (s:=A.decideAll ρ r) (fun i hi => (hs _ hi).2)] at he
  exact ⟨fun _ hi => (hs _ hi).1,he⟩

theorem selection {g : Rat}
    (hm : ∀ i ∈ A.slots, ∀ q ∈ A.claims i,
      ρ*rs A.slots (fun k => (r k).event (A.veto i q k)) ≤ 1/1000)
    (hn : ∀ i ∈ A.slots, ∀ q ∈ A.claims i, 0 ≤ A.value q)
    (hc : let s := A.decideAll ρ r
          rs A.slots (fun i => rs (A.saved s i) A.value) ≤
            g + rs A.slots (fun i => offValue (A.fee i) (s i))) :
    rs A.slots (fun i => rs (A.claims i) A.value)*((999/1000)*ρ) ≤
      g + ρ*rs A.slots (fun i => (r i).mean (A.fee i)) := by
  have he := (selected hd hv hp hu).2
  rw [score,rs_congr (xs:=A.slots) (f:=fun i => (thin ρ (r i)).mean (offValue (A.fee i)))
    (g:=fun i => ρ*(r i).mean (A.fee i)) (fun i _ => thin_cost _ _),rs_smul] at he
  have hv' := rs_mono fun i hi => guaranteed hd hv hp hu hi (hm i hi) (hn i hi)
  rw [rs_mul] at hv'
  exact (show ∀ x y z u v w : Rat, x-y ≤ z-u → v ≤ u → y ≤ w+x → v ≤ w+z by intros;grind)
    _ _ _ _ _ _ he hv' hc
#print axioms selection

end Offers
end ConstrainedForest.Law
