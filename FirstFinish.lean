import LocalRebuild
/-! Replacing every residual node at once obtains the final arity-21 layout of a surviving participant. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {q : Branch I.n} {P A B C : I.Cut} {U V S : Position I}
    {s : I.Site} {y : I.Point} {t e : Rat}

def compactFirst (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (q : Branch I.n) :=
  Strata.splice q.top (H.preliminary d M q) (H.simplifyNode d M)

def twoClear (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (q : Branch I.n) :=
  FG.Evades q.kids (FG.safeEdges q.kids (H.firstGraph d M q)) 2

variable (h : H.Placed d y) (hm : H.Ready M)
    (hl : q.Legal) (hp : sub q.top H.P) (hk : q.kids.length ≤ arityLimit)
    (ht : Strata.excess (H.market d M) q.top ≤ firstSlack)
    (hc : ∀ A ∈ q.kids, Strata.excess (H.market d M) A ≤ firstSlack)
include h hm hl hp hk ht hc

theorem Placed.first_finish (hb : ∀ r ∈ H.preliminary d M q, ¬H.twoClear d M r) :
    Layout (fun A => A ∈ q.kids) (Capped q.p 21 (H.smallSquare d M))
      q.top (H.compactFirst d M q) := by
  have hf := h.first_layout hm hl hp hk ht hc
  apply (hf.local_splice (rule':=Capped q.p 21 (H.smallSquare d M)) (F:=H.simplifyNode d M)
    hl.toDivision ?_).1
  intro r hr
  obtain ⟨hs,hg,hp',hd⟩ := hf.member _ hr
  have hh := h.simplified hm hg (sub_trans hs hp) hd (hb _ hr)
  rwa [hp'] at hh

#print axioms Placed.first_finish
end ConstrainedForest.Instance.TrailSystem
