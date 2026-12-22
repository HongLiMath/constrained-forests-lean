import SourceMean
/-! The sum of ordinary prices loses at most the suppressed weight from the original base. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

def sourceFace := if a q.top then q.p else 0
def Wzero := rs (H.sourceBook L a) (sourceFace (sourceFlag L a))
def sourcePrice (e : Link I) := if sourceFlag L a q.top then e.extraCost H d else e.ticket H d
def sourceJ := H.localSpend d M q (H.sourcePrice d L a q)
def Jall := rs (H.sourceBook L a) (H.sourceJ d M L a)
def Jordinary := rs (H.sourceBook L a) (fun q => if sourceFlag L a q.top then H.sourceJ d M L a q else 0)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : ConvexRecovery N)
include g

theorem face_eq : H.Wzero L a=rs L (sourceFace a) := by
  rw [Wzero,g.source_eq]
  have he := coincident_sum (p:=fun q => sourceFlag L a q.top)
    (g.history.regional (sourceFlag L a)).unique g.history.unique
    (fun _ hh => g.history.unchanged hh) Branch.p
  exact he.trans (rs_congr fun _ hq => by simp [sourceFace,g.flag hq])

theorem face_point (hq : q ∈ L) :
    sourceFace a q ≤ q.tax id ∧ q.tax id ≤ sourceFace a q+waiting q a := by
  have hp := (g.history.member _ hq).2.2.pos
  have hl := (g.history.member _ hq).2.1
  cases ha : a q.top with
  | true =>
    have he : q.k=2 := by rw [Branch.k,g.binary _ hq ha];rfl
    simp only [sourceFace,waiting,ha,↓reduceIte,Branch.tax,he,id,Rat.add_zero]
    exact (show ∀ p : Rat, p ≤ (2-1)*p ∧ (2-1)*p ≤ p by intros;grind) _
  | false =>
    simp only [sourceFace,waiting,ha,Bool.false_eq_true,↓reduceIte,Rat.zero_add]
    exact ⟨Rat.le_trans (Rat.le_of_lt hp) (hl.weight_bound (Rat.le_of_lt hp)).1,
      (show ∀ k p : Rat, 0 < p → (k-1)*p ≤ k*p by intros;grind) _ _ hp⟩

theorem ordinary_base :
    H.Wzero L a ≤ base L ∧ base L ≤ H.Wzero L a+61*μ*W := by
  rw [g.face_eq,base]
  refine ⟨rs_mono fun _ hq => (g.face_point hq).1,?_⟩
  apply Rat.le_trans _ (price_add Rat.le_refl g.suppressed)
  rw [waitingSum,←rs_add]
  exact rs_mono fun _ hq => (g.face_point hq).2

end Prepared
end ConstrainedForest.Instance.TrailSystem
