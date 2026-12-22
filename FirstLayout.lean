import FirstRooms
/-! Instantiation of the density algorithm on each participating parent of the actual hierarchy. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {q : Branch I.n} {P A B C : I.Cut} {U V S : Position I}
    {s : I.Site} {y : I.Point} {t e : Rat}

def preliminary (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (q : Branch I.n) :=
  denseBook (H.pairMass d M) (firstPower 10) {q with kids := q.kids.take arityLimit}

def FirstNode (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (q : Branch I.n) :=
  GoodDensity (H.bar d M) (H.pairMass d M) arityLimit
    (firstPower 6) (firstPower 8) (firstPower 10) q

theorem excess_bar (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (A : I.Cut) :
    Strata.excess (H.market d M) A = H.bar d M A-2 := by
  rw [Strata.excess,Strata.degree,market_cut]

theorem bar_upper (ht : Strata.excess (H.market d M) A ≤ t) : H.bar d M A ≤ 2+t := by
  rw [excess_bar] at ht
  exact (show ∀ a b : Rat, a-2 ≤ b → a ≤ 2+b by intros; grind) _ _ ht

theorem surplus_upper (ht : H.bar d M A ≤ 2+t) : Strata.excess (H.market d M) A ≤ t := by
  rw [excess_bar]
  exact (show ∀ a b : Rat, a ≤ 2+b → a-2 ≤ b by intros; grind) _ _ ht

theorem Placed.first_layout (h : H.Placed d y) (hm : H.Ready M)
    (hl : q.Legal) (hp : sub q.top H.P) (hk : q.kids.length ≤ arityLimit)
    (ht : Strata.excess (H.market d M) q.top ≤ firstSlack)
    (hc : ∀ A ∈ q.kids, Strata.excess (H.market d M) A ≤ firstSlack) :
    Layout (fun A => A ∈ q.kids) (fun r => r.p=q.p ∧ H.FirstNode d M r)
      q.top (H.preliminary d M q) := by
  have hg : DenseData q.top (H.bar d M) (H.pairMass d M) arityLimit
      firstSlack (firstPower 6) (firstPower 8) (firstPower 10) :=
    ⟨fun _ hd => h.pair_system hm hd hp,fun _ hd _ hs => h.pair_cut hm hd hs,
      bar_upper ht,fp_nn _,fp_nn _,first_density_room,first_density_budget⟩
  rw [preliminary,List.take_of_length_le hk]
  exact dense_layout hg hl hk (fun _ ha => bar_upper (hc _ ha))
#print axioms Placed.first_layout
end ConstrainedForest.Instance.TrailSystem
