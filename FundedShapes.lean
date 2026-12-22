import PrescriptionScale
/-! The residual spanning vector after reserving a copy of every request. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n)

def askMass (G : FG.Graph I.Cut) (l : Request I) :=
  H.figureMass d M q G l.1
def unreserved (G : FG.Graph I.Cut) (p : Rat) :=
  Allocation.residual (Link.rate H) (requests q G) p (H.ratio d M q) (H.askMass d M q G)
def asked (G : FG.Graph I.Cut) (l : Request I) : Law (Draw I) :=
  (H.figure d M q G l.1).push (markDraw l.1 l.2)
def leftLaw (G : FG.Graph I.Cut) (p : Rat) (N : Decomposer (Link I)) :=
  (ends M).distribution q.classes (H.localList d M q) (H.unreserved d M q G p) N
def labelled (G : FG.Graph I.Cut) (p : Rat) (N : Decomposer (Link I)) :=
  Law.mix (requests q G) p (H.asked d M q G) ((H.leftLaw d M q G p N).push Draw.plain)

variable {H d M q} {r : Branch I.n} {A B C : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {L : Book I.n} {U V : Position I}
    {G T : FG.Graph I.Cut} {v : FG.Edge I.Cut} {t p j w : Rat}
    {g : FG.Edge I.Cut → Link I} {xs : List (Link I)}
open Cuts Allocation
variable {b η : Rat} {K : Nat} {N : Decomposer (Link I)} {l : Request I} {x : Draw I}

structure Funded (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (q : Branch I.n)
    (G : FG.Graph I.Cut) (t p w : Rat) : Prop where
  supply : H.Supply d M q t G
  allowed : ∀ l ∈ requests q G, Permitted q G l
  reserve : Reserve (H.localList d M q) (Link.rate H) (requests q G) p q.k t (H.ratio d M q)
    (H.askMass d M q G)
  vector : (ends M).SpanningVector q.top q.classes (H.localList d M q) (H.unreserved d M q G p)
  factor : 1/H.ratio d M q ≤ 1+w

theorem Supply.reserve (u : H.Supply d M q t G) (h : H.Placed d y) (hm : H.Ready M)
    (hg : Joins q.kids G) (hz : Enabling G)
    (hd : GoodDensity (H.bar d M) (H.pairMass d M) K b η j q)
    (hs : sub q.top H.P) (hc : PrescriptionScale K b η j t p w) :
    H.Funded d M q G t p w := by
  have hv : ∀ {l}, l ∈ requests q G → Permitted q G l := fun {_} => request_valid u.legal hg hz
  obtain ⟨hl,hj,hb⟩ := hc.cost u.legal hd.arity G
  obtain ⟨h1,h2⟩ := recovery_factor hc.error hd.floor hc.leeway hc.half
  have hh := (h.pair_system hm u.legal.toDivision hs).dense_upper u.legal.many
    (Rat.le_trans hd.total hc.surplus)
  have ha : Reserve (H.localList d M q) (Link.rate H) (requests q G) p q.k t
      (H.ratio d M q) (H.askMass d M q G) := by
    exact ⟨u.rates,hc.positive,hl,h1,hh,u.positive,hb,
      fun _ he _ hx => u.figure_cap (hv he).1 hx,
      fun _ he => u.figure_total (hv he).1,h.stock_density hm u.legal⟩
  exact ⟨u,fun _ he => hv he,ha,h.vector hm u.legal ha hd.room hj,h2⟩
end ConstrainedForest.Instance.TrailSystem
