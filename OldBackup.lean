import FiveColors
/-! Backup trees at surviving original blocks, whose children may have been combined in either pass. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

def previous := (H.book d).any fun r => decide (q.top=r.top)
def newBackup := (ends M).greedy (H.localList d M q) (Link.ticket H d) q.classes
def backupAt := if H.previous d q then emergency d M q else H.newBackup d M q
def backupEdges := (H.backupAt d M q).map (graphEnd (ends M))

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : ConvexRecovery N)
include g

omit g in
theorem previous_mem : H.previous d q=true ↔ ∃ r ∈ H.book d, q.top=r.top := by
  simp [previous]

include h
theorem reserve_again (hq : q ∈ L) (hp : H.previous d q=true) :
    (ends M).connects q.top q.classes (reserves d q) := by
  obtain ⟨r,hr,he⟩ := previous_mem.mp hp
  obtain ⟨_,hl,hv⟩ := h.placed.coarse.member _ hr
  obtain ⟨x,y,hx,hy,hz⟩ := hv.attained hl
  have hu : r.p ≤ q.p := by
    rw [←hz]
    exact (g.history.member _ hq).2.2.close x y (he.symm ▸ hx) (he.symm ▸ hy)
  intro D hc hd
  rw [he] at hd
  obtain ⟨x,y,hx,hy,hs,ht⟩ := h.placed.toPriced.reserve_crossing hr hd
  have hf := Bool.eq_false_iff.mpr (fun ht => Bool.noConfusion (hs.symm.trans (hc _ _ ht)))
  exact ⟨.reserve x y,in_reserves.mpr ⟨x,y,rfl,he.symm ▸ hx,he.symm ▸ hy,hf,Rat.le_trans ht hu⟩,
    by simp [Ends.openEdge,ends,Link.src,Link.dst,hs]⟩

theorem reserve_again_tree (hq : q ∈ L) (hp : H.previous d q=true) :
    (ends M).candidate q.top q.classes (reserves d q) (emergency d M q) := by
  have hs := reserve_support d M q
  have ht := Ends.greedy_spec hs (g.reserve_again h hq hp) (fun _ => 0)
  exact ⟨ht.unique,fun _ hi => (ht.mem _ hi).1,
    ht.is_tree hs (g.history.member _ hq).2.1.nonempty⟩

end Prepared
end ConstrainedForest.Instance.TrailSystem
