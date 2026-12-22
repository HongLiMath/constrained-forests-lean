import NewBackup
/-! Backup purchases connect the uncombined children and are priced at actual terminal distances. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

def actualFee (i : Edge I.Vertex) := d i.1 i.2

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : ConvexRecovery N)
include g h

theorem backup_local (hq : q ∈ L) (he : e ∈ H.backupAt d M q) : e.localAt q=true := by
  unfold backupAt at he
  split at he
  next hp => exact (from_reserve H (g.history.member _ hq).2.1
    ((g.reserve_again_tree h hq hp).2.1 _ he)).2.1
  next hp => exact (List.mem_filter.mp
    ((g.insert_tree h hq (Bool.eq_false_iff.mpr hp)).2.1 _ he)).2

theorem backup_connector (hq : q ∈ L) : Connector q (H.backupEdges d M q) := by
  have hl := (g.history.member _ hq).2.1
  have ht : (ends M).tree q.top q.classes (H.backupAt d M q) := by
    unfold backupAt
    split
    next hp => exact (g.reserve_again_tree h hq hp).2.2
    next hp => exact (g.insert_tree h hq (Bool.eq_false_iff.mpr hp)).2.2
  apply to_connector hl ht
  intro i hi
  have hh := g.backup_local h hq hi
  obtain ⟨h1,h2,_⟩ := end_info M hl hh
  rw [←h1,←h2]
  exact hh

theorem backup_spend (hf : H.TrailBound d) (hq : q ∈ L) :
    rs (H.backupEdges d M q) (actualFee d) ≤
      q.weight + 2*H.localSpend d M q (Link.ticket H d) := by
  obtain ⟨hs,hl,hp⟩ := g.history.member _ hq
  have hh := g.local_ticket_nn hq
  have hn : 0 ≤ H.localSpend d M q (Link.ticket H d) :=
    rs_nonneg (fun _ he => Rat.mul_nonneg (h.placed.local_rate_nn h.ready q _ he) (hh _ he))
  have hz := Rat.le_of_lt hp.pos
  have hw : 0 ≤ q.weight := Rat.mul_nonneg Rat.natCast_nonneg hz
  have ht := (g.backup_connector h hq).size
  rw [backupEdges,List.length_map] at ht
  rw [backupEdges,rs_map]
  unfold backupAt at ht ⊢
  split
  next hb =>
    rw [if_pos hb] at ht
    have he : rs (emergency d M q) (fun e => actualFee d (graphEnd (ends M) e)) ≤
        rs (emergency d M q) (fun _ => q.p) := by
      apply rs_mono
      intro i hi
      obtain ⟨x,y,rfl,_,_,_,hb⟩ := in_reserves.mp ((g.reserve_again_tree h hq hb).2.1 _ hi)
      exact hb
    rw [rs_const] at he
    exact Rat.le_trans he ((show ∀ n p k x : Rat, n+1=k → 0 ≤ p → 0 ≤ x → n*p ≤ k*p+2*x by
      intro n p k x hq hn hm;rw [←hq];grind) _ _ _ _ ht hz hn)
  next hb =>
    have hv := Bool.eq_false_iff.mpr hb
    apply Rat.le_trans _ (Rat.le_trans (g.insert_cost h hq hv)
      ((show ∀ x y : Rat, 0 ≤ x → y ≤ x+y by intros;grind) _ _ hw))
    exact rs_mono fun i hi => Rat.le_trans
      (from_inventory hf hs hl ((g.insert_tree h hq hv).2.1 _ hi)).price (i.length_bound H d)

end Prepared
end ConstrainedForest.Instance.TrailSystem
