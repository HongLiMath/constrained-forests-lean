import SevenBudget
/-! A prepared hierarchy, before contraction. Every active node is a regular nonroot binary merger. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

structure Prepared (W : Rat) : Prop where
  history : H.Coarse d L
  ordinary : H.Participants d M L a ξ
  binary : ∀ q ∈ L, a q.top=true → q.kids.length=2
  base_eq : base L=base (H.book d)
  suppressed : waitingSum L a ≤ 61*μ*W
  error : rs L (Strata.cost (H.market d M)) ≤ 7*ξ*W
  new_top : ∀ q ∈ L, (∀ v ∈ H.book d, q.top ≠ v.top) → Strata.excess (H.market d M) q.top ≤ ξ

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace SecondPass
variable (z : H.SecondPass d M L a N s W C F)
include z

theorem ordinary_cap (hr : r ∈ H.finalBook d M L a N)
    (ha : H.isOrdinary d M L a N r.top=true) :
    H.bufferAt d r.p=false ∧ r.top ≠ H.P ∧ r.kids.length=2 ∧
    Strata.excess (H.market d M) r.top ≤ ξ ∧
    ∀ A ∈ r.kids, Strata.excess (H.market d M) A ≤ ξ := by
  obtain ⟨q,hq,hv⟩ := z.final_pass.source.mp hr
  rw [z.ordinary_flag hq hv] at ha
  simp only [Bool.and_eq_true,decide_eq_true_iff] at ha
  obtain ⟨hh,hg,_⟩ := z.kept_node hq ha.1 hv
  obtain ⟨hs,_,hp⟩ := (z.final_pass.atNode _ hq).member _ hv
  change r.p=q.p at hp
  refine ⟨hp.symm ▸ z.start.eligible.regular _ hq hh,?_,ha.2,
    Rat.le_trans (surplus_upper hg.parent) (height_le _),
    fun _ hx => Rat.le_trans (surplus_upper (hg.children _ hx)) (height_le _)⟩
  intro he
  rw [he] at hs
  exact z.start.eligible.below _ hq hh
    (BSet.ext fun x => ⟨(z.start.history.member _ hq).1 x,hs x⟩)

theorem prepare (hb : waitingSum L a ≤ waitingRate*W) (he : base L=base (H.book d))
    (hx : ∀ q ∈ L, (∀ v ∈ H.book d, q.top ≠ v.top) → Strata.excess (H.market d M) q.top ≤ ξ) :
    H.Prepared d M (H.finalBook d M L a N) (H.isOrdinary d M L a N) W := by
  refine ⟨z.final_pass.after,
    ⟨fun _ hr ha => (z.ordinary_cap hr ha).1,fun _ hr ha => (z.ordinary_cap hr ha).2.1,
     fun _ hr ha => (z.ordinary_cap hr ha).2.2.2.1,fun _ hr ha => (z.ordinary_cap hr ha).2.2.2.2⟩,
    fun _ hr ha => (z.ordinary_cap hr ha).2.2.1,z.final_pass.base_eq.trans he,
    z.waiting_bound hb,z.final_error,?_⟩
  intro r hr hn
  obtain ⟨q,hq,hv⟩ := z.final_pass.source.mp hr
  by_cases ht : r.top=q.top
  · rw [ht]
    exact hx _ hq (fun _ he he' => hn _ he (ht.trans he'))
  · exact z.inserted hq hv ht

end SecondPass
end ConstrainedForest.Instance.TrailSystem
