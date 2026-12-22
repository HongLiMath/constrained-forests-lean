import MixedTrial
/-! A participant is regular and below the root. Its children and its own top have square slack. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (D : PairSolver I) (N : Decomposer (Link I)) (q r : Branch I.n)

variable {H d M D N q r} {L : Book I.n} {A B : I.Cut} {v : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat}

namespace Arena
variable (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.firstRows d M)) (hn : ConvexRecovery N)
    (hd : Matching.Edmonds D)
include h hi ht hn hd

omit hi ht hn hd in
theorem surviving_original (hq : q ∈ H.book d) (hs : H.firstSurvives d M N q=true) :
    H.bufferAt d q.p=false ∧ H.large d q=false ∧ q.top ≠ H.P := by
  obtain ⟨hb,hl,hp,_⟩ := (h.placed.first_iff hq).mp (Bool.and_eq_true _ _ |>.mp hs).1
  exact ⟨hb,hl,hp⟩

theorem mixed_cap (hr : r ∈ H.mixed d M D N) (ha : H.secondActive d M N r.top=true) :
    H.bufferAt d r.p=false ∧ r.top ≠ H.P ∧ r.kids.length ≤ 21 ∧ H.smallSquare d M r.top ∧
      ∀ A ∈ r.kids, H.smallSquare d M A := by
  have v := h.mixed_pass hi ht hn hd
  obtain ⟨q,hq,he⟩ := v.source.mp hr
  rw [h.mixed_flag hi ht hn hd hq he] at ha
  simp only [Bool.or_eq_true,decide_eq_true_iff] at ha
  obtain ⟨hs,_,hp⟩ := (v.atNode _ hq).member _ he
  change r.p=q.p at hp
  have hx : r.top ≠ H.P := by
    intro hx
    have heq : r.top=q.top :=
      BSet.ext fun x => ⟨hs x,fun hh => hx.symm ▸ (v.before.member _ hq).1 x hh⟩
    exact (h.surviving_original hq (ha.resolve_left (fun hn => hn heq))).2.2 (heq.symm.trans hx)
  rw [hp]
  rw [mix,combined] at he
  split at he
  next hb =>
    have hh := h.placed.large_inserted h.ready hq hd hb he
      (ha.resolve_right (fun hh => Bool.noConfusion (hb.symm.trans (h.surviving_original hq hh).2.1)))
    exact ⟨by simp [large] at hb;exact hb.1,hx,Nat.le_trans hh.few (by decide),hh.parent,hh.children⟩
  next =>
    have hh : H.firstSurvives d M N q=true := by
      cases hf : H.firstSurvives d M N q with
      | true => rfl
      | false =>
        rw [firstFinal,if_neg (by simp [hf])] at he
        simp [hf,List.mem_singleton.mp he] at ha
    have hc := ((h.first_retain hi ht hn hq hh).member _ he).2.2
    exact ⟨(h.surviving_original hq hh).1,hx,hc.bound,hc.parent,hc.children⟩

end Arena
end ConstrainedForest.Instance.TrailSystem
