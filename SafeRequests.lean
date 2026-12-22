import ShapeLabels
/-! Every label is realizable. The global tested pair rows certify its zero requirement. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n)

variable {H d M q} {r : Branch I.n} {A B C : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {L : Book I.n} {U V : Position I}
    {G T : FG.Graph I.Cut} {v : FG.Edge I.Cut} {t p j w : Rat}
    {g : FG.Edge I.Cut → Link I} {xs : List (Link I)}

variable {b : Request I}
theorem request_valid (hl : q.Legal) (hj : Joins q.kids G) (hz : Enabling G)
    (hb : b ∈ requests q G) : Permitted q G b := by
  rw [requests] at hb
  split at hb
  next hm =>
    rcases List.mem_append.mp hb with h|h
    · obtain ⟨⟨A,B⟩,he,rfl⟩ := List.mem_map.mp h
      have hh := (safe_iff hl.unique).mp (show Adj (safeEdges q.kids G) A B from .inl he)
      have hl' := Pendant.single hl.unique hj hl.many hh.left hh.dropLeft
      have hr' := Pendant.single hl.unique hj hl.many hh.right hh.dropRight
      refine ⟨?_,fun _ => release_zero (hl.disjoint hh.left hh.right hh.ne) (hz _ _ hh.edge)⟩
      change Pendant q.kids G (release I A B)
      unfold release
      split
      · exact hh.pair hl.unique hj hm
      · split <;> assumption
    · obtain ⟨A,ha,rfl⟩ := List.mem_map.mp h
      obtain ⟨hx,hc⟩ := List.mem_filter.mp ha
      exact ⟨Pendant.single hl.unique hj hl.many hx
        ((join_test (without_sub hl.unique A).unique G).mp hc),fun he => by contradiction⟩
  next => contradiction

theorem Arena.enabling (h : H.Arena d M s) (hc : H.Coarse d L) (hq : q ∈ L)
    (hf : H.bufferAt d q.p=false) (ht : I.Tested s.y (H.pairPass d M q)) {z : Rat}
    (hz : z ≤ 1/5) (hl : ∀ A ∈ q.kids, H.bar d M A ≤ 2+z)
    (he : 22*z+H.overhead s < t) : Enabling (H.localGraph d M q t) := by
  intro A B hab hA hB
  obtain ⟨ha,hb,hn,hx⟩ := (h.placed.pair_matrix h.ready q.kids).heavy_iff.mp hab
  rw [pairMass,if_neg hn] at hx
  exact h.pair_forced hc hq hf ht ha hb hn hA hB hz (hl _ ha) (hl _ hb) (lt_le he hx)
end ConstrainedForest.Instance.TrailSystem
