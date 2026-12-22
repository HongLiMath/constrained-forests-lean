import DominancePayment
/-! Count the two orientations together so the marking test is fixed before any representative is drawn. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

def sourceGray := H.localSpend d M q (Link.grayCost H d)
def sourceDir (b : Bool) := rs (H.atSource d L a q) fun k => H.dirBill d k b
def markFee := H.sourceGray d M q + (H.sourceDir d L a q true+H.sourceDir d L a q false)
def lossMark := decide (uPower 30*q.p < H.markFee d M L a q)
def lossMarkList := (H.ordList L a).filter (H.lossMark d M L a)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : ConvexRecovery N)
include g h

omit g in
theorem no_negative_gray (e : Link I) (he : e ∈ H.inventory d M) : 0 ≤ e.grayCost H d := by
  unfold Link.grayCost
  split
  · exact Rat.le_refl
  exact h.placed.in_price h.ready he

theorem gray_sources : rs (H.sourceBook L a) (H.sourceGray d M) ≤ H.Jng d M := by
  unfold sourceGray
  rw [sourceBook,trialBook,region_spend g.plan.pass.after]
  exact h.placed.owned_bound h.ready g.plan.pass.after (no_negative_gray h)

omit g in
theorem gray_positive (q : Branch I.n) : 0 ≤ H.sourceGray d M q :=
  rs_nonneg fun _ he => Rat.mul_nonneg (h.placed.local_rate_nn h.ready _ _ he)
    (no_negative_gray h _ (List.mem_filter.mp he).1)

omit g in
theorem dir_positive (L : Book I.n) (a : I.Cut → Bool) (q : Branch I.n) (b : Bool) :
    0 ≤ H.sourceDir d L a q b :=
  rs_nonneg fun _ hi => h.placed.dir_nonneg (atSource_iff.mp hi).1 b

theorem dir_sources (b : Bool) :
    rs (H.sourceBook L a) (fun q => H.sourceDir d L a q b) = H.Jdir d (fun _ => b) :=
  g.by_source h (fun k => H.dirBill d k b)

omit g in
theorem mark_positive (L : Book I.n) (a : I.Cut → Bool) (q : Branch I.n) :
    0 ≤ H.markFee d M L a q := by
  have he := price_add (gray_positive h q) (price_add (dir_positive h L a q true)
    (dir_positive h L a q false))
  rwa [Rat.zero_add,Rat.zero_add] at he

end Prepared
end ConstrainedForest.Instance.TrailSystem
