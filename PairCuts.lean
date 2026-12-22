import PairEntries
/-! The local finite cut function is exactly the capacity of the union in the full market. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {q : Branch I.n} {P A B C : I.Cut} {U V S : Position I}
    {s : I.Site} {y : I.Point} {t e : Rat}

theorem empty_bar (H : I.TrailSystem) (d : Table I.n) (M : Engine I) :
    H.bar d M (unite []) = 0 := by
  rw [←market_cut]
  apply rs_eq_zero
  intro a _
  have hh : ∀ z : Node I.n, up (unite []) z=false :=
    fun z => Bool.eq_false_iff.mpr (fun he => by simpa using up_unite.mp he)
  simp [hh]

variable (h : H.Placed d y) (hm : H.Ready M)
include h hm
theorem Placed.pair_cut (hd : Division P V) (hu : Subfamily V U) :
    cut (H.bar d M) (H.pairMass d M) U = H.bar d M (unite U) := by
  induction U with
  | nil =>
    rw [empty_bar]
    simp [cut,vol]
    decide +kernel
  | cons A U ih =>
    have ha := hu.incl _ (List.mem_cons_self ..)
    obtain ⟨hn,hu'⟩ := List.nodup_cons.mp hu.unique
    have ht : Subfamily V U := ⟨hu',fun _ he => hu.incl _ (List.mem_cons_of_mem _ he)⟩
    have h1 := ih ht
    have h2 := (h.pair_matrix hm V).merge (one_in ha) ht.incl (H.bar d M)
    rw [(h.pair_matrix hm V).one ha _,vol_single,pair_row hd ha ht hn,h1,
      List.singleton_append] at h2
    rw [unite_cons]
    exact (show ∀ a b x y z : Rat, a+b=x+2*z → a+b=y+2*z → x=y by
      intros; grind) _ _ _ _ _ h2 (bar_pair (disjoint_children hd ha ht.incl hn))

theorem Placed.pair_system (hd : Division P V) (hp : sub P H.P) :
    Cuts.System V (H.bar d M) (H.pairMass d M) := by
  refine ⟨h.pair_matrix hm V,hd.unique,fun _ ha => h.pair_out_nn hm hd ha,?_⟩
  intro U hu hn
  rw [h.pair_cut hm hd hu]
  apply h.bar_lower hm
  · exact unite_sub fun _ ha _ hx => hp _ (hd.below _ (hu.incl _ ha) _ hx)
  · obtain ⟨A,ha⟩ := hn
    obtain ⟨x,hx⟩ := hd.live _ (hu.incl _ ha)
    exact ⟨x,sub_unite ha _ hx⟩
#print axioms Placed.pair_system
end ConstrainedForest.Instance.TrailSystem
