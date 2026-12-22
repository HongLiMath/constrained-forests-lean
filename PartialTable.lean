import PartialPalette
/-! At a regional source above or disjoint from the block of the second color, only the load of the first color is needed. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s)
include g h

omit g in
theorem partial_table (hx : H.Marking d M X)
    (hj : j ∈ H.groups d) (ht : loadOn (H.tracker d M j) (X 0)<1)
    (hc : ∀ k ∈ H.starts d, H.identified d k j → X 1 k.1=false ∨ X 1 k.2=false) :
    H.paintPrice d M X j ≤ loadOn (H.tracker d M j) (X 0) := by
  refine Rat.le_trans (paint_min (H.partial_available d M X j 0)) ?_
  rw [free_paint (fun k hk he => partial_equal h.ready hx.1 hk he (hc _ hk he))
    (fun k hk he => partial_miss h.ready hx.1 hk he (hc _ hk he))]
  have hv : ∀ i, M.need (H.sites d j) (H.coreNetwork d j) (oneHue X 0 i) ≤
      loadOn (H.tracker d M j) (oneHue X 0 i) := by
    intro i
    have hh : i=0 ∨ i=1 := by omega
    rcases hh with rfl|rfl
    · apply Rat.le_trans (h.placed.track_cover h.ready hj (hx.small 0) ht)
      change _ ≤ loadOn (H.tracker d M j) (X 0)
      rw [tracker,load_add]
      exact (show ∀ x y : Rat, 0 ≤ y → x ≤ x+y by intros;grind) _ _
        (units_valid.load _)
    exact empty_track h.ready _ _ _
  have he := M.paint_cost _ _ _ hv
  rw [tracked_ink] at he
  have hn : loadOn (H.tracker d M j) (oneHue X 0 1)=0 :=
    rs_eq_zero fun _ _ => Rat.zero_mul _
  rw [hn,Rat.add_zero] at he
  exact he

theorem partial_source (hx : H.Marking d M X)
    (hr : r ∈ H.sourceBook L a) (hf : sourceFlag L a r.top=false)
    (ht : H.recordedCut d M L a H.P (X 0)<1) (ho : Upstream r (X 1)) :
    H.sourcePaint d M L a X r ≤ H.regCharge d M L a (X 0) r := by
  have hz := g.charge_inside h hr (g.plan.regional_layout.member _ hr).1 (X 0)
  rw [regCharge,if_neg (by simp [hf])] at hz ⊢
  apply rs_mono
  intro j hj
  refine partial_table h hx (atSource_iff.mp hj).1 (le_lt (Rat.le_trans
    (rs_ge (fun _ hm => (g.table_legal h hm).load _) hj) hz) ht) ?_
  intro k hk he
  have hn := ho _ _ (g.start_at h hj hk he)
  change (X 1 k.1=true → X 1 k.2=true → False) at hn
  cases hb : X 1 k.1 with
  | false => exact .inl rfl
  | true => exact .inr (Bool.eq_false_iff.mpr (hn hb))

end Prepared
end ConstrainedForest.Instance.TrailSystem
