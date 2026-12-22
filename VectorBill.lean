import GreenTickets
/-! Local vector bills, with the restricted table charging only the exterior cost. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : ConvexRecovery N)
include g h

omit g h in
theorem vector_bill (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (r : Branch I.n) (b : Bool) :
    linkCost d (H.regionVector d M L a b r)=linkCost d (H.regionDirect d M b r)+
      rs (H.atSource d L a r) (fun j => linkCost d (H.regionTable d M b j)) := by
  rw [regionVector,linkCost,bill_add]
  exact congrArg (_+·) (rs_flat _ _ _)

theorem full_bill (hf : H.TrailBound d) (hr : r ∈ H.regionList L a) :
    linkCost d (H.regionVector d M L a false r) ≤
      1000001*H.sourceJ d M L a r + 1000000*rs (H.atSource d L a r) (H.outCost d) := by
  obtain ⟨hs,hh⟩ := Sampled.proper_region.mp hr
  have hd : linkCost d (H.regionDirect d M false r) ≤ H.sourceJ d M L a r := by
    unfold sourceJ sourcePrice
    simp only [hh,Bool.false_eq_true,if_false]
    exact g.inner_bill h hf hs false
  have he : rs (H.atSource d L a r) (fun j => linkCost d (H.regionTable d M false j)) ≤
      rs (H.atSource d L a r) (fun j => 1000000*(H.inCost d j + H.outCost d j)) :=
    rs_mono fun _ hj => h.placed.full_cost h.ready (atSource_iff.mp hj).1
  rw [rs_smul,rs_add] at he
  rw [vector_bill]
  exact (show ∀ a b c d e : Rat, a ≤ b → c ≤ 1000000*(d+e) → d ≤ b →
    a+c ≤ 1000001*b+1000000*e by intros;grind) _ _ _ _ _ hd he (g.green_tickets h hr)

theorem restricted_bill (hf : H.TrailBound d) (hr : r ∈ H.regionList L a) :
    linkCost d (H.regionVector d M L a true r) ≤
      2*H.localSpend d M r (Link.extraCost H d)+2000000*rs (H.atSource d L a r) (H.outCost d) := by
  rw [vector_bill]
  apply price_add
  · apply Rat.le_trans (g.inner_bill h hf (Sampled.proper_region.mp hr).1 true)
    rw [localSpend,localSpend,←rs_smul]
    apply rs_mono
    intro e _
    exact (show ∀ a b : Rat, a*(2*b) ≤ 2*(a*b) by intros;grind) _ _
  rw [←rs_smul]
  exact rs_mono fun _ hj => h.placed.cheap_cost h.ready (atSource_iff.mp hj).1

theorem foreign_bill :
    rs (H.regionList L a) (fun r => rs (H.atSource d L a r) (H.outCost d))
      ≤ rs (H.groups d) (H.outCost d) := by
  rw [←g.by_source h]
  apply rs_included (g.plan.regional_layout.unique.filter _) (fun _ hr => (List.mem_filter.mp hr).1)
  exact fun _ _ => rs_nonneg fun _ hj => h.placed.out_nn (atSource_iff.mp hj).1

end Prepared
end ConstrainedForest.Instance.TrailSystem
