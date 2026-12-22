import FirstTrial
/-! All provisional local sources meet the numerical hypotheses and use globally tested zero sets. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (N : Decomposer (Link I)) (q : Branch I.n)

variable {H d M N q} {L : Book I.n} {A B : I.Cut} {r : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat}

namespace Arena
variable (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.firstRows d M)) (hn : ConvexRecovery N)
include h hi ht

theorem first_funded (hq : q ∈ H.book d) (ha : H.firstActive d M q.top=true)
    (hr : r ∈ H.firstPlan d M q) :
    H.Funded d M r (H.firstGraph d M r) (firstPower 5) (firstPower 14) firstRate := by
  have v := h.placed.first_trial h.ready
  have hx := v.pass.source.mpr ⟨q,hq,hr⟩
  obtain ⟨hs,hl,_⟩ := v.pass.after.member _ hx
  obtain ⟨_,_,hp,hd⟩ := (h.placed.active_layout h.ready hq ha).member r hr
  have hf : H.bufferAt d r.p=false := by rw [hp]; exact v.start.regular _ hq ha
  have hy : I.Tested s.y (H.pairPass d M r) :=
    ht.sub fun _ he => List.mem_flatMap.mpr ⟨_,hx,he⟩
  have he := first_threshold (h.common_input hi).overhead
  have hu := h.placed.supply h.ready v.pass.after hx (fp_pos 5)
  have hs' := h.placed.first_sparse h.ready hl hs hd
  apply hu.reserve h.placed h.ready hs'.connected _ hd hs first_scale
  have hb : firstPower 6 ≤ 1/5 :=
    (show ∀ a : Rat, 100*a ≤ 1 → a ≤ 1/5 by intro a; grind) _ (fp_small (by decide))
  exact h.enabling v.pass.after hx hf hy hb
    (fun _ ha' => child_bound hs'.toSystem (show GoodDensity _ _ _ _ _ _ _ from hd).total ha') he

include hn
theorem first_rates : H.Rates d M (H.firstRegions d M) (H.firstFlags d M)
    firstSlack firstRate (H.firstSources d M N) := by
  have hz := Rat.le_of_lt firstSlack_pos
  have hl : firstSlack < 1 :=
    (show ∀ a : Rat, 100*a ≤ 1 → a < 1 by intros; grind) _ (fp_small (show 0 < 100 by decide))
  exact (h.placed.first_trial h.ready).filled h.placed h.ready (h.common_input hi) hn hz hl
    (fun _ hq ha _ hr => (h.first_funded hi ht hq ha hr).tickets hn)

end Arena
end ConstrainedForest.Instance.TrailSystem
