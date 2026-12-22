import FirstLayout
/-! Capacity filtering and the final recursive split at every uncharged first-pass node. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {q : Branch I.n} {P A B C : I.Cut} {U V S : Position I}
    {s : I.Site} {y : I.Point} {t e : Rat}

def localGraph (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (q : Branch I.n) (t : Rat) :=
  Cuts.heavy q.kids (H.pairMass d M) t

def firstGraph (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (q : Branch I.n) :=
  H.localGraph d M q (firstPower 5)

def simplifyNode (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (q : Branch I.n) :=
  trim q.p (H.firstGraph d M q) q.kids.length q.kids

variable (h : H.Placed d y) (hm : H.Ready M)
    (hl : q.Legal) (hp : sub q.top H.P) (hd : GoodDensity (H.bar d M) (H.pairMass d M) arityLimit (firstPower 6) (firstPower 8) (firstPower 10) q)
include h hm hl hp hd
theorem Placed.first_sparse :
    Sparse q.kids (H.bar d M) (H.pairMass d M) (H.firstGraph d M q) (firstPower 3) := by
  have hs := h.pair_system hm hl.toDivision hp
  have hg := fp_anti (show 3 ≤ 6 by decide)
  have he := price_add (Rat.le_refl (a:=2)) hg
  refine ⟨hs,fun _ ha => Rat.le_trans (child_bound hs hd.total ha) he,?_,
    Rat.le_trans (hs.light_bound (fp_nn 5)) (first_light_bound hd.arity),
    fp_small (by decide)⟩
  rw [h.pair_cut hm hl.toDivision ⟨hl.unique,whole _⟩,hl.united]
  exact Rat.le_trans hd.bound he

theorem Placed.simplified (hb : ¬FG.Evades q.kids (FG.safeEdges q.kids (H.firstGraph d M q)) 2) :
    Layout (fun A => A ∈ q.kids) (Capped q.p 21 (H.smallSquare d M))
      q.top (H.simplifyNode d M q) := by
  have hs := h.first_sparse hm hl hp hd
  have hf : TrimData q.top q.kids (H.firstGraph d M q) (H.bar d M) (H.pairMass d M)
      (firstPower 3) (fun A => A ∈ q.kids) (H.smallSquare d M) := by
    refine ⟨hs,hb,hl.toDivision,?_,?_,Rat.le_trans hd.total (fp_anti (by decide))⟩
    · intro A ha
      exact ⟨ha,Rat.le_trans (surplus_upper (hs.peak A ha)) (Rat.le_trans
        (fp_anti (show 1 ≤ 3 by decide)) ((show ∀ a b : Rat, 0 ≤ a → 10000*a ≤ b → a ≤ b
          by intros; grind) _ _ (fp_nn _) fp_square))⟩
    · intro S hi _ he
      rw [h.pair_cut hm hl.toDivision hi] at he
      exact Rat.le_trans (surplus_upper he) first_final_square
  exact hf.layout ⟨_,hl.first_mem⟩
end ConstrainedForest.Instance.TrailSystem
