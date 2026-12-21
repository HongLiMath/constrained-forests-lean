import Reassemble
/-! Distance certificates for individual physical pieces. On each such
piece one common nearest terminal attains both endpoint depths. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Rounding Piecewise

theorem Kruskal.Profile.congr {n : Nat} {P : BSet (Fin n)} {d : Table n} {f g : Fin n → Rat}
    (h : Profile P d f) (he : ∀ a, P a = true → g a = f a) : Profile P d g := by
  constructor
  · intro a ha; rw [he _ ha]; exact h.pos _ ha
  · intro a b ha hb; rw [he _ ha,he _ hb]; exact h.path ha hb
  · intro a b c ha hb hc
    rw [he _ ha,he _ hb,he _ hc]; exact h.star ha hb hc

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def radius (x : Pin I) := depth H.P (x.dist d)
def SameNearest (x z : Pin I) :=
  ∃ b, H.P b = true ∧ H.radius d x = x.dist d b ∧ H.radius d z = z.dist d b
structure Fair (s : LineSeg I) : Prop where
  nn : 0 ≤ s.len
  left : Profile H.P d (s.x.dist d)
  right : Profile H.P d (s.y.dist d)
  step : Close H.P (s.x.dist d) (s.y.dist d) s.len
structure Straight (s : LineSeg I) : Prop extends H.Fair d s where
  exactLen : gap (H.radius d s.x) (H.radius d s.y) = s.len
  witness : H.SameNearest d s.x s.y

variable {H d} {p : Trail I} {q : Tile I} {a : Fragment I} {s : LineSeg I}
    {x : Pin I} {t : Rat} {y : I.Point}
namespace Placed
variable (h : H.Placed d y)
include h
theorem pin_radius (hx : H.AtPin d q p t x) :
    H.radius d x = q.height H.P d t :=
  depth_agree h.exists_term (fun _ ha => hx.distance _ (h.contained _ ha))

theorem pin_profile (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (hx : H.AtPin d q p t x) :
    Profile H.P d (x.dist d) := by
  obtain ⟨hl,hu⟩ := h.tile_range hp hq hx.onCell
  have he := h.location (h.ground hp _ (mem_tiles.mp hq).1.mem) hl hu
  exact he.profile.congr (fun _ ha => hx.distance _ (h.contained _ ha))

theorem straight (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (hs : H.Follows d p q s) :
    H.Straight d s := by
  have hn := hs.nn
  obtain ⟨l,r,hl,hr,he,hf⟩ := hs
  refine ⟨⟨hn,h.pin_profile hp hq hl,h.pin_profile hp hq hr,?_⟩,?_,?_⟩
  · intro a ha
    have hk := h.contained _ ha
    rw [hl.distance _ hk,hr.distance _ hk,hf]
    exact along_diff _ _ he
  · rw [h.pin_radius hl,h.pin_radius hr,hf]
    exact h.tile_gap hp hq hl.onCell hr.onCell he
  · obtain ⟨b,hb,hm⟩ := h.tile_nearest hp hq
    have hk := h.contained _ hb
    refine ⟨b,hb,?_⟩
    rw [h.pin_radius hl,h.pin_radius hr,hl.distance _ hk,hr.distance _ hk,
      hm _ hl.onCell,hm _ hr.onCell]
    exact ⟨rfl,rfl⟩
theorem part_straight (hp : p ∈ H.G) (hs : s ∈ H.parts d p) : H.Straight d s := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  obtain ⟨q,hq,he⟩ := h.fragment_spec hp ha
  exact h.straight hp hq he.interval
end Placed
end Instance.TrailSystem
end ConstrainedForest
