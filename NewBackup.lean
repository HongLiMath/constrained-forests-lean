import OldBackup
/-! At an inserted block the small excess gives a spanning tree bound without any reserve edges. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : ConvexRecovery N)
include g h

omit g h in
theorem xi_below : ξ < 1 := by rw [←up_xi];exact up_small (by decide)

omit h in
theorem local_ticket_nn (hq : q ∈ L) : Nonnegative (H.localList d M q) (Link.ticket H d) := by
  intro e he
  have hm := local_fee g.history hq (e:=e) (List.mem_filter.mp he).2
  exact Rat.le_trans (by rw [hm.1];exact Rat.le_of_lt (g.history.member _ hq).2.2.pos)
    (e.ticket_ge H d)

theorem backup_cover (hq : q ∈ L) (hp : H.previous d q=false) :
    (ends M).Cover q.top q.classes (H.localList d M q) (H.scaledRate ξ) 0 := by
  obtain ⟨hs,hl,_⟩ := g.history.member _ hq
  apply h.placed.scaled_cover h.ready hl hs (Rat.le_of_lt xi_pos) xi_below
  exact g.new_top _ hq (fun _ hr he =>
    Bool.noConfusion (hp.symm.trans (previous_mem.mpr ⟨_,hr,he⟩)))

theorem insert_scan (hq : q ∈ L) (hp : H.previous d q=false) :
    (ends M).Scan (H.localList d M q) (Link.ticket H d) q.top q.classes (H.newBackup d M q) :=
  Ends.greedy_spec (H.local_support d M (g.history.member _ hq).2.1)
    ((g.backup_cover h hq hp).connects (by decide +kernel)) _

theorem insert_tree (hq : q ∈ L) (hp : H.previous d q=false) :
    (ends M).candidate q.top q.classes (H.localList d M q) (H.newBackup d M q) := by
  have hl := (g.history.member _ hq).2.1
  have hs := g.insert_scan h hq hp
  exact ⟨hs.unique,fun _ he => (hs.mem _ he).1,hs.is_tree (H.local_support d M hl) hl.nonempty⟩

theorem insert_cost (hq : q ∈ L) (hp : H.previous d q=false) :
    rs (H.newBackup d M q) (Link.ticket H d) ≤
      2*H.localSpend d M q (Link.ticket H d) := by
  have hl := (g.history.member _ hq).2.1
  have hn := h.placed.local_rate_nn h.ready q
  have hh := g.local_ticket_nn hq
  obtain ⟨_,hz,_,hv⟩ := lift_value (Rat.le_of_lt xi_pos) xi_below
  have ht := (g.insert_scan h hq hp).bound (H.local_support d M hl) hl.nonempty
    (fun _ he => he) (fun _ he => Rat.mul_nonneg (Rat.le_of_lt hz) (hn _ he))
    Rat.le_refl (g.backup_cover h hq hp) (.inl rfl) hh (U:=0) Rat.le_refl
  rw [Rat.zero_mul,Rat.add_zero] at ht
  apply Rat.le_trans ht
  rw [localSpend,←rs_smul]
  apply rs_mono
  intro e he
  change (liftRate ξ * e.rate H)*e.ticket H d ≤ _
  rw [Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right
    ((show ∀ a b : Rat, a ≤ 1+b → b < 1 → a ≤ 2 by intros;grind) _ _ hv xi_below)
    (Rat.mul_nonneg (hn _ he) (hh _ he))

end Prepared
end ConstrainedForest.Instance.TrailSystem
