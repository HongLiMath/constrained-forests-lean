import GateSupply
/-! For four terminals the sum of distances on an interval is at least the smaller endpoint sum. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal BSet Planar Strata FG Off Paint
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {L : Book I.n} {a : I.Cut → Bool} {r : Branch I.n} {k j : Key I} {b c : Bool}
    {p : Trail I} {q : Tile I} {i : LineSeg I} {v w : Pin I} {s : I.Site} {y : I.Point}
    {x z u f : I.Vertex} {A B X U V : I.Cut} {D D' : Gates I} {τ t θ : Rat} {l : Nat}

theorem four_along {m t a b c e x y z w : Rat} (ht : 0≤t) (hu : t≤m)
    (ha : a≤m+x ∧ x≤m+a) (hb : b≤m+y ∧ y≤m+b) (hc : c≤m+z ∧ z≤m+c)
    (he : e≤m+w ∧ w≤m+e) :
    let s := along m t a x+along m t b y+along m t c z+along m t e w
    a+b+c+e≤s ∨ x+y+z+w≤s := by
  dsimp only [Kruskal.along,least]
  split <;> split <;> split <;> split <;> grind

def PhysicalPin (H : I.TrailSystem) (d : Table I.n) (v : Pin I) : Prop :=
  ∀ a b c f, H.P a=true → H.P b=true → H.P c=true → H.P f=true →
    ∃ z, H.K z=true ∧ d z a+d z b+d z c+d z f ≤
      v.dist d a+v.dist d b+v.dist d c+v.dist d f

theorem physical_site (ha : H.K x=true) : H.PhysicalPin d (.site x) :=
  fun _ _ _ _ _ _ _ _ => ⟨x,ha,Rat.le_refl⟩

namespace Placed
variable (h : H.Placed d y)
include h
theorem four_pin (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (hx : H.AtPin d q p t v) :
    H.PhysicalPin d v := by
  intro a b c f ha hb hc hf
  have hi := h.ground hp _ (mem_tiles.mp hq).1.mem
  have hu := h.move hi.left hi.right hi.bounded
  obtain ⟨ht,hr⟩ := h.tile_range hp hq hx.onCell
  rw [hx.distance _ (h.contained _ ha),hx.distance _ (h.contained _ hb),
    hx.distance _ (h.contained _ hc),hx.distance _ (h.contained _ hf)]
  rcases four_along ht hr (hu _ (h.contained _ ha)) (hu _ (h.contained _ hb))
    (hu _ (h.contained _ hc)) (hu _ (h.contained _ hf)) with hl|hl
  · exact ⟨_,hi.left,hl⟩
  exact ⟨_,hi.right,hl⟩

theorem part_physical (hp : p ∈ H.G) (hi : i ∈ H.parts d p) :
    H.PhysicalPin d i.x ∧ H.PhysicalPin d i.y := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  obtain ⟨q,hq,he⟩ := h.fragment_spec hp ha
  obtain ⟨_,_,hl,hr,_⟩ := he.interval
  exact ⟨h.four_pin hp hq hl,h.four_pin hp hq hr⟩

theorem oriented_physical (hp : p ∈ H.G) (hi : i ∈ H.orient d j b p) :
    H.PhysicalPin d i.x ∧ H.PhysicalPin d i.y := by
  unfold orient at hi
  split at hi
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    exact (h.part_physical hp (List.mem_reverse.mp ha)).symm
  exact h.part_physical hp hi
end Placed
end ConstrainedForest.Instance.TrailSystem
