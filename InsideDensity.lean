import InsideLocal
/-! Density times rank is the exact local capacity, also on a closed proper restriction. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n)

variable {H d M q} {r : Branch I.n} {A B C : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {L : Book I.n} {U V : Position I}
    {G T : FG.Graph I.Cut} {v : FG.Edge I.Cut} {t p j w : Rat}
    {g : FG.Edge I.Cut → Link I} {xs : List (Link I)}

open Cuts
variable (h : H.Placed d y) (hm : H.Ready M)
include h hm
theorem Placed.load_density (hl : q.Legal) :
    Strata.load (H.market d M) q = density (H.pairMass d M) q.kids * (q.k-1) := by
  have h1 := hl.subset_degree (H.market d M)
  have he : Strata.degree (H.market d M) = H.bar d M := funext (H.market_cut d M)
  rw [he] at h1
  have h2 := h.pair_cut hm hl.toDivision (U:=q.kids) ⟨hl.unique,whole _⟩
  rw [cut,hl.united] at h2
  have h3 := density_eq hl.many (H.pairMass d M)
  exact (show ∀ k L S R v ρ : Rat, 2*L=S-R → S-v=R → ρ*(2*(k-1))=v → L=ρ*(k-1)
    by intros; grind) _ _ _ _ _ _ h1 h2 h3

theorem Placed.stock_density (hl : q.Legal) :
    rs (H.localList d M q) (Link.rate H) =
      density (H.pairMass d M) q.kids * (q.k-1) := by
  rw [local_load,h.load_density hm hl]

theorem Placed.inner_density (hl : q.Legal) (hu : Subfamily q.kids U) (hk : 2 ≤ U.length) :
    (ends M).internal (H.localList d M q) (Link.rate H) (unite U) =
      density (H.pairMass d M) U * ((U.length:Rat)-1) := by
  rw [inner_stock H d M hl hu.incl,h.load_density hm (hl.restrict hu hk)]
  rfl

omit h hm in
theorem inner_single_zero (hl : q.Legal) (ha : A ∈ q.kids) (f : Link I → Rat) :
    (ends M).internal (H.localList d M q) f A = 0 := by
  apply rs_eq_zero
  intro e he
  have ht := (end_info M hl (List.mem_filter.mp he).2).2.2.2.2
  have hh : (ends M).within A e = false := by
    apply Bool.eq_false_iff.mpr
    intro hg
    obtain ⟨h1,h2⟩ := (Bool.and_eq_true _ _).mp hg
    simp only [Ends.openEdge,Branch.classes_eq,hl.together ha h1 h2,Bool.not_true] at ht
    contradiction
  rw [hh,ind_false,Rat.mul_zero]
end ConstrainedForest.Instance.TrailSystem
