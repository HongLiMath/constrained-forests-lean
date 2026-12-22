import DirectedSweep
/-! A polynomial list of breakpoints suffices for an exact bound on the number of broken arcs and guest changes. -/
set_option autoImplicit false
namespace ConstrainedForest.FourWay
open Paint
variable {α : Type} {R : Leg α → Prop} {x y z : α} {es : List (Leg α)} {b c : Bool}

namespace Levels
variable (V : Levels α) {ds : Mesh} {r : Rat} {f : Leg α → Rat}

theorem arc_area (hr : 0≤r) (hm : Part 0 r (V.splits es) ds)
    {e : Leg α} (he : e ∈ es) (hn : 0≤f e)
    (hl : ∀ b, V.left e.y b ≤ V.left e.x b+f e)
    (hu : ∀ b, V.right e.x b ≤ V.right e.y b+f e) :
    area ds (fun t => faults (V.read t) e) ≤ 4*f e := by
  have h1 := V.reading he false
  have h2 := V.reading he true
  change area ds (fun t =>
    dip (V.left e.x false) (V.left e.y false) t+
    dip (V.left e.x true) (V.left e.y true) t+
    dip (V.right e.y false) (V.right e.x false) t+
    dip (V.right e.y true) (V.right e.x true) t) ≤ _
  rw [area_add,area_add,area_add,show 4*f e=f e+f e+f e+f e by grind]
  exact price_add (price_add (price_add
    (dip_measure hm hr h1.1 h1.2.1 hn (hl false))
    (dip_measure hm hr h2.1 h2.2.1 hn (hl true)))
    (dip_measure hm hr h1.2.2.2 h1.2.2.1 hn (hu false)))
    (dip_measure hm hr h2.2.2.2 h2.2.2.1 hn (hu true))

theorem minimum (hr : 0<r) (hn : Nonnegative es f)
    (hl : ∀ e ∈ es, ∀ b, V.left e.y b ≤ V.left e.x b+f e)
    (hu : ∀ e ∈ es, ∀ b, V.right e.x b ≤ V.right e.y b+f e) :
    let t := V.choose es r
    0<t ∧ t<r ∧ r*V.fee es t≤4*rs es f := by
  have hm := mesh_spec (Rat.le_of_lt hr) (V.splits es)
  obtain ⟨⟨i,hi,he⟩,hs⟩ := hm.min_sample hr (V.fee es)
  rw [show r-0=r by grind] at hs
  have hh := (hm.valid i hi).2
  rw [he] at hh
  refine ⟨hh.1,hh.2,Rat.le_trans hs ?_⟩
  unfold fee
  rw [area_rs,←rs_smul]
  exact rs_mono fun _ he => V.arc_area (Rat.le_of_lt hr) hm he (hn _ he) (hl _ he) (hu _ he)
end Levels

theorem guest_bound (F : α → Types) (es : List (Leg α)) :
    changes es (tones F) ≤ rs (lanes es) (faults F) := by
  rw [lanes,rs_append,rs_map,←rs_add]
  exact rs_mono (fun _ _ => Types.reverse_pair _ _)
#print axioms Levels.minimum
end ConstrainedForest.FourWay
