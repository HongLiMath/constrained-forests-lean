import ChooseStable
/-! The actual sequence of whole-tree trials and the final per-participant index. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

structure SmallStart : Prop where
  history : H.Coarse d L
  eligible : H.Participants d M L a κ
  arity : ∀ q ∈ L, a q.top=true → q.kids.length ≤ 24

def secondPlan := if a q.top then levels (H.bar d M) heightAt q j else [q]
def secondStage := Strata.splice H.P L (H.secondPlan d M a j)
def secondRegions := H.trialBook L a (H.secondPlan d M a j)
def secondFlags := later L a (H.secondPlan d M a j)
def secondRows := (H.secondStage d M L a j).flatMap (H.pairPass d M)
def indexAt := chosenLevel L a (H.bar d M) q

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace SmallStart
variable (g : H.SmallStart d M L a)
include g

theorem ladder (hq : q ∈ L) (ha : a q.top=true) :
    Ladder (H.bar d M) heightAt 24 q := by
  have ht := height_kappa 0
  exact ⟨(g.history.member _ hq).2.1,
    ⟨rfl,g.arity _ hq ha,bar_upper (Rat.le_trans (g.eligible.top _ hq ha) ht),
      fun _ hA => bar_upper (Rat.le_trans (g.eligible.children _ hq ha _ hA) ht)⟩,
    height_mono⟩

theorem plan (j : Nat) : H.TrialPlan d M L a κ (H.secondPlan d M a j) := by
  refine ⟨⟨g.history,?_⟩,fun _ _ hx => by simp [secondPlan,hx],g.eligible⟩
  intro q hq
  rw [secondPlan]
  split
  next ha => exact (g.ladder hq ha).refineAt j
  next => exact Refinement.keep (g.history.member _ hq).2.1

theorem choose (hq : q ∈ L) (ha : a q.top=true) :
    H.indexAt d M L a q < 48 ∧ inSync L a (H.bar d M) q (H.indexAt d M L a q)=true :=
  choose_sync g.history hq (g.eligible.below _ hq ha) ha (fun _ hh => g.ladder hh)

theorem cap (hq : q ∈ L) (ha : a q.top=true) (hr : r ∈ H.secondPlan d M a j q) :
    Capped q.p 24 (bounded (H.bar d M) (heightAt j)) r := by
  rw [secondPlan,if_pos ha] at hr
  exact (Layout.member ((g.ladder hq ha).stage j) r hr).2.2

theorem weak (hq : q ∈ L) (ha : a q.top=true) (hr : r ∈ H.secondPlan d M a j q)
    (hs : levelStable (H.bar d M) heightAt q j=true) :
    weakSet (H.bar d M) (heightAt (j+1)) r.kids=none := by
  rw [secondPlan,if_pos ha] at hr
  have hh := g.ladder hq ha
  exact ((hh.stage j).advance hh.legal (height_mono j)).2.2 hs _ hr
end SmallStart
end ConstrainedForest.Instance.TrailSystem
