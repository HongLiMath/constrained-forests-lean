import Density
/-! The graph of a retained core. Keep the end links of each green path
in subdivided form, so that the full directed walk is also available. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal Rounding
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def greenAt (j : Key I) (p : Trail I) := if H.green d j p then H.parts d p else []
def belonging (j : Key I) := H.G.flatMap (H.greenAt d j)
def guestsAt (j : Key I) (p : Trail I) :=
  if H.green d j p then [] else
    ((H.fragments d p).filter (fun z => decide (z.side = some j))).map Fragment.seg
def guests (j : Key I) := H.G.flatMap (H.guestsAt d j)
def otherEdges (j : Key I) := H.guests d j ++ H.hooks d false j
def coreNetwork (j : Key I) := H.belonging d j ++ H.otherEdges d j
def cheapNetwork (j : Key I) := inflate 0 (H.belonging d j) ++ inflate 2 (H.otherEdges d j)
def inCost (j : Key I) := I.copySize*rs H.G (fun p => if H.green d j p then H.pathCost p else 0)
def outCost (j : Key I) := networkCost I (H.otherEdges d j)
def sites (j : Key I) : I.Cut := fun a => (H.starts d).any fun k =>
  decide (H.identified d k j ∧ (k.1 = a ∨ k.2 = a))

variable {H d} {j : Key I} {p : Trail I} {s : LineSeg I} {a : I.Vertex}
theorem sites_iff : H.sites d j a = true ↔
    ∃ k ∈ H.starts d, H.identified d k j ∧ (k.1 = a ∨ k.2 = a) := by
  simp [sites]
theorem mem_belonging : s ∈ H.belonging d j ↔
    ∃ p ∈ H.G, H.green d j p = true ∧ s ∈ H.parts d p := by
  rw [belonging,List.mem_flatMap]
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  cases he : H.green d j p <;> simp [greenAt,he]
theorem mem_guests : s ∈ H.guests d j ↔
    ∃ p ∈ H.G, H.green d j p = false ∧
    ∃ a ∈ H.fragments d p, a.side = some j ∧ a.seg = s := by
  rw [guests,List.mem_flatMap]
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  cases he : H.green d j p <;> simp [guestsAt,he,and_assoc]

namespace Placed
variable {y : I.Point} (h : H.Placed d y)
include h
theorem sites_sub (j : Key I) : BSet.sub (H.sites d j) H.P := by
  intro a ha
  obtain ⟨k,hk,_,he⟩ := sites_iff.mp ha
  have ht := h.key_terms (start_key hk)
  rcases he with rfl | rfl
  · exact ht.1
  · exact ht.2

theorem belonging_fair (hs : s ∈ H.belonging d j) : H.Fair d s := by
  obtain ⟨p,hp,_,hm⟩ := mem_belonging.mp hs
  exact (h.part_straight hp hm).toFair
theorem guest_fair (hs : s ∈ H.guests d j) : H.Fair d s := by
  obtain ⟨p,hp,_,a,ha,_,rfl⟩ := mem_guests.mp hs
  exact (h.part_straight hp (List.mem_map.mpr ⟨a,ha,rfl⟩)).toFair
theorem other_fair (hj : j ∈ H.groups d) (hs : s ∈ H.otherEdges d j) : H.Fair d s :=
  (List.mem_append.mp hs).elim (fun he => h.guest_fair he) (fun he => (h.hook_spec hj he).1)

theorem core_fair (hj : j ∈ H.groups d) (hs : s ∈ H.coreNetwork d j) : H.Fair d s :=
  (List.mem_append.mp hs).elim (fun he => h.belonging_fair he) (fun he => h.other_fair hj he)
theorem core_domination (hj : j ∈ H.groups d) :
    Dominates (H.sites d j) d Pin.site (H.coreNetwork d j) := by
  intro a ha
  have ht := h.sites_sub j _ ha
  refine ⟨fun x => x.dist d a,fun b hb => h.terminal_metric.symm (h.sites_sub j _ hb) ht,?_⟩
  exact fun _ hs => gap_shift ((h.core_fair hj hs).step _ ht)
theorem belonging_cost (j : Key I) : networkCost I (H.belonging d j) = H.inCost d j := by
  rw [networkCost,belonging,span_flat,inCost]
  apply congrArg (I.copySize*·)
  apply rs_congr
  intro p hp
  cases he : H.green d j p <;> simp [greenAt,he,h.parts_length hp]
end Placed
end ConstrainedForest.Instance.TrailSystem
