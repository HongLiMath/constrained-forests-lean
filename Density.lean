import Dominate
/-! The explicit pseudometric used for the exterior table. The premium
pays twice every occupied level up to the rounded bottleneck. -/
set_option autoImplicit false
namespace ConstrainedForest
open Rounding Kruskal
variable {α : Type} {n : Nat}

structure Pseudo (P : BSet α) (d : α → α → Rat) : Prop where
  nn : ∀ a b, P a = true → P b = true → 0 ≤ d a b
  diag : ∀ a, P a = true → d a a = 0
  symm : ∀ {a b}, P a = true → P b = true → d a b = d b a
  tri : ∀ {a b c}, P a = true → P b = true → P c = true → d a c ≤ d a b + d b c

theorem Pseudo.restrict {P Q : BSet α} {d : α → α → Rat}
    (h : Pseudo P d) (hs : BSet.sub Q P) : Pseudo Q d :=
  ⟨fun _ _ ha hb => h.nn _ _ (hs _ ha) (hs _ hb),fun _ ha => h.diag _ (hs _ ha),
   fun ha hb => h.symm (hs _ ha) (hs _ hb),
   fun ha hb hc => h.tri (hs _ ha) (hs _ hb) (hs _ hc)⟩
theorem Pseudo.add {P : BSet α} {d e : α → α → Rat} (h : Pseudo P d) (g : Pseudo P e) :
    Pseudo P (fun a b => d a b+e a b) := by
  constructor
  · intro a b ha hb
    exact Rat.add_nonneg (h.nn _ _ ha hb) (g.nn _ _ ha hb)
  · intro a ha; rw [h.diag _ ha,g.diag _ ha,Rat.add_zero]
  · intro a b ha hb; rw [h.symm ha hb,g.symm ha hb]
  · intro a b c ha hb hc
    rw [show ∀ w x y z : Rat, w+x+(y+z) = w+y+(x+z) by intros; grind]
    exact price_add (h.tri ha hb hc) (g.tri ha hb hc)

theorem Kruskal.UltraOn.pseudo {P : BSet (Fin n)} {u : Table n} (h : UltraOn P u) :
    Pseudo P u := by
  refine ⟨h.nn,h.diag,h.symm,?_⟩
  intro a b c ha hb hc
  have := h.nn _ _ ha hb
  have := h.nn _ _ hb hc
  have := h.strong ha hb hc
  grind

theorem Rounding.GridPrices.premium_mono {q : Phase} {xs : List Rat} (h : GridPrices q xs) :
    MonoOn (premium xs) := by
  intro a b _ hab
  apply rs_mono
  intro p hp
  have := (h.price _ hp).pos
  unfold tranche; split <;> split <;> grind

theorem Dominates.walk {P : BSet (Fin n)} {d : Table n} {site : Fin n → α}
    {xs ys : List (Leg α)} {a b : Fin n} (h : Dominates P d site xs) (hd : Pseudo P d)
    (ha : P a = true) (hb : P b = true)
    (hw : Walk (fun e => e ∈ xs ∨ (⟨e.y,e.x,e.len⟩ : Leg α) ∈ xs) (site a) ys (site b)) :
    d a b ≤ span ys := by
  obtain ⟨F,hf,hl⟩ := h _ ha
  have ht := hl.walk hw
  rw [hf _ ha,hf _ hb,hd.diag _ ha,gap,if_pos (hd.nn _ _ ha hb),
    show ∀ r : Rat, r-0=r by intros; grind] at ht
  exact ht

namespace Instance.TrailSystem.Placed
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {y : I.Point}
    (h : H.Placed d y)
include h
theorem terminal_metric : Pseudo H.P d :=
  ⟨h.nonneg,fun _ ha => h.diag _ (h.contained _ ha),
    fun ha hb => h.sym (h.contained _ ha) (h.contained _ hb),
    fun ha hb hc => h.tri (h.contained _ ha) (h.contained _ hb) (h.contained _ hc)⟩

theorem weighted_metric : Pseudo H.P (H.weightedDist d) :=
  h.terminal_metric.add ((H.coarse_ultra d h.nonneg).map (grid_prices H d).premium_mono
    (grid_prices H d).premium_zero).pseudo
end Instance.TrailSystem.Placed

namespace Instance.Site.Focus
open TrailSystem
variable {I : Instance} {w : I.Site} {v : I.Vertex} {b : I.Batch} {cut : I.PinCut} {s : Off.SplitOne}
theorem density_bound (h : w.Focus v b) (hm : I.MinPins w.y cut) (hs : Off.Mader s)
    (hi : w.Listed v b) :
    let H := w.trails v cut s
    let d := w.nowD v
    Pseudo H.P (H.weightedDist d) ∧ Dominates H.P (H.weightedDist d) Pin.site (H.exterior d) ∧
    networkCost I (H.exterior d) ≤ outerFactor*w.W v cut := by
  have hp := h.placed hm hs
  exact ⟨hp.weighted_metric,hp.exterior_domination,h.exterior_cost hm hs hi⟩
end Instance.Site.Focus
end ConstrainedForest
#print axioms ConstrainedForest.Instance.Site.Focus.density_bound
