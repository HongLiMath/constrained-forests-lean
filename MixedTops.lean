import MixedCaps
/-! Only the top of a substituted book can contribute inactive weight. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (D : PairSolver I) (N : Decomposer (Link I)) (q r : Branch I.n)

def waitingSum (L : Book I.n) (a : I.Cut → Bool) := rs L (fun q => waiting q a)

variable {H d M D N q r} {L : Book I.n} {A B : I.Cut} {v : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat}

namespace Arena
variable (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.firstRows d M)) (hn : ConvexRecovery N)
    (hd : Matching.Edmonds D)
include h hi ht hn hd

theorem second_participants : H.Participants d M (H.mixed d M D N) (H.secondActive d M N) κ := by
  have hz : squareK ≤ κ :=
    (show ∀ x y : Rat, 0 < x → 100*x ≤ y → x ≤ y by intros;grind)
      _ _ squareK_pos kappa_gap
  have hv := fun {r : Branch I.n} (hr : r ∈ H.mixed d M D N) => h.mixed_cap hi ht hn hd hr
  exact ⟨fun _ hr ha => (hv hr ha).1,fun _ hr ha => (hv hr ha).2.1,
    fun _ hr ha => Rat.le_trans (hv hr ha).2.2.2.1 hz,
    fun _ hr ha _ hA => Rat.le_trans ((hv hr ha).2.2.2.2 _ hA) hz⟩

theorem inactive_top (hq : q ∈ H.book d) (hr : r ∈ H.mix d M D N q) (he : r.top=q.top) :
    waitingSum (H.mix d M D N q) (H.secondActive d M N) =
      if H.firstSurvives d M N q then 0 else r.weight := by
  have hv := (h.mixed_pass hi ht hn hd).atNode _ hq
  rw [waitingSum,rs_single hv.unique hr]
  · rw [waiting,h.mixed_flag hi ht hn hd hq hr];simp [he]
  · intro v hv' hd'
    have hn' : v.top ≠ q.top :=
      fun ht' => hd' (hv.top_inj hr hv' (ht'.trans he.symm))
    simp [waiting,h.mixed_flag hi ht hn hd hq hv',hn']

theorem inactive_large (hq : q ∈ H.book d) (hb : H.large d q=true) :
    waitingSum (H.mix d M D N q) (H.secondActive d M N) =
      H.majorPrice d q * H.residualArity d M (H.largeLinks d M D) q D := by
  have hr : H.bigTop d M (H.largeLinks d M D) q D ∈ H.mix d M D N q := by
    rw [mix,combined,if_pos hb]
    exact List.mem_cons_self
  have hx : H.firstSurvives d M N q ≠ true := fun ht' =>
    Bool.noConfusion (hb.symm.trans (h.surviving_original hq ht').2.1)
  rw [h.inactive_top hi ht hn hd hq hr rfl,if_neg hx,Branch.weight,top_count,
    majorPrice,if_pos hb,Rat.mul_comm]
  rfl

end Arena
end ConstrainedForest.Instance.TrailSystem
