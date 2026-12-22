import StableRoomBounds
/-! Stable nodes have an intact usable graph and the normalized vector has the required slack. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

def secondGraph := H.localGraph d M q (secondCut j)
structure StableNode : Prop where
  legal : q.Legal
  included : sub q.top H.P
  parent : H.bar d M q.top ≤ 2+heightAt j
  children : ∀ A ∈ q.kids, H.bar d M A ≤ 2+heightAt j
  gap : Gap q.kids (H.bar d M) (H.pairMass d M) (heightAt (j+1))
  sparse : Sparse q.kids (H.bar d M) (H.pairMass d M) (H.secondGraph d M j q) (secondDust j)
  intact : Intact q.kids (H.secondGraph d M j q)
  density : GoodDensity (H.bar d M) (H.pairMass d M) 24 (24*heightAt j) (heightAt j) (heightAt j) q

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

theorem height_dust (j : Nat) : heightAt j ≤ secondDust j ∧ 100*secondDust j ≤ 1 ∧
    0 < secondCut j := (height_bounds j).2.2.2.2.2.2

theorem Placed.stable_node (h : H.Placed d y) (hm : H.Ready M) (hj : j < 48)
    (hl : q.Legal) (hp : sub q.top H.P) {p : Rat}
    (hc : Capped p 24 (bounded (H.bar d M) (heightAt j)) q)
    (hw : weakSet (H.bar d M) (heightAt (j+1)) q.kids=none) :
    H.StableNode d M j q := by
  have hs := h.pair_system hm hl.toDivision hp
  have hg := weak_absent hl.unique hc.bound hw (fun _ hu => h.pair_cut hm hl.toDivision hu)
  have he : cut (H.bar d M) (H.pairMass d M) q.kids ≤ 2+heightAt j := by
    rw [h.pair_cut hm hl.toDivision ⟨hl.unique,whole _⟩,hl.united]
    exact hc.parent
  have hx := second_space hc.bound hj (Cuts.System.child_sum
    (h:=H.bar d M) (e:=heightAt j) hc.children)
  obtain ⟨hz,hd,ht⟩ := height_dust j
  have hm' := price_add (Rat.le_refl (a:=2)) hz
  have hv : Sparse q.kids (H.bar d M) (H.pairMass d M) (H.secondGraph d M j q)
      (secondDust j) :=
    ⟨hs,fun _ ha => Rat.le_trans (hc.children _ ha) hm',Rat.le_trans he hm',
      Rat.le_trans (hs.light_bound (Rat.le_of_lt ht)) hx.2.2,hd⟩
  have hh : heightAt j ≤ 24*heightAt j :=
    (show ∀ x : Rat, 0 ≤ x → x ≤ 24*x by intros;grind) _ (height_nn _)
  exact ⟨hl,hp,hc.parent,hc.children,hg,hv,hv.intact hg (second_dust_gap hj),
    ⟨hc.bound,Rat.le_trans hc.parent (price_add Rat.le_refl hh),hx.1,hs.dense_lower hl.many he,
      hs.gap_room hl.many he hg (height_nn _) hx.2.1⟩⟩
end ConstrainedForest.Instance.TrailSystem
