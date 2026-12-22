import LegCover
/-! A parity cut of distinct fundamental shores has width two. Equal shores have zero load. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open Planar BSet Kruskal Rect Strata
variable {n : Nat} (P : Mask n) (d : Table n) (T : Graph (Fin n)) (E : CircuitFinder)
    (x : Fin n) (t : Rat) (Z : Links n)

variable {P d T E x t Z} {X : Mask n} {G S : Graph (Fin n)}
    {i k : Edge (Fin n)}

theorem Tree.width_parity (h : Tree (verts P) T) (hi : i ∈ T) (hk : k ∈ T) (hn : i≠k) :
    width T (mixCut (shore (verts P) T i) (shore (verts P) T k))=2 := by
  apply rat_card_eq
  have he (X Y : Mask n) (hl : ∀ e ∈ T, straddles X e=true → straddles Y e≠true) :
      (width T (mixCut X Y):Rat)=(width T X:Rat)+(width T Y:Rat) := by
    rw [width_cast,width_cast,width_cast,←rs_add]
    apply rs_congr
    intro e hx
    rw [straddles_mix]
    exact (show ∀ a b : Bool, (a=true → b≠true) → ind (a != b)=ind a+ind b by decide +kernel)
      _ _ (hl _ hx)
  rw [he _ _ (fun e hx h1 h2 =>
    hn (((h.shore_cross hi hx).mp h1).symm.trans ((h.shore_cross hk hx).mp h2))),
    h.width_one hi,h.width_one hk]
  decide +kernel

theorem Covered.parity (h : Covered P d T t Z G) (ht : 0 < t)
    (hh : Tree (verts P) T) (hi : i ∈ T) (hk : k ∈ T)
    (hm : Stable G (mixCut (shore (verts P) T i) (shore (verts P) T k))) :
    loadOn Z (mixCut (shore (verts P) T i) (shore (verts P) T k)) < 2*t := by
  by_cases hn : i=k
  · subst k
    have hu : loadOn Z (mixCut (shore (verts P) T i) (shore (verts P) T i))=0 := by
      apply rs_eq_zero
      intro E _
      simp [mixCut,Rat.zero_mul]
    rw [hu]
    exact Rat.mul_pos (by decide +kernel) ht
  exact (h.bound _ hm).2 (hh.width_parity hi hk hn)

theorem Covered.difference (h : Covered P d T t Z G) (ht : 0 < t)
    (hh : Tree (verts P) T) (hi : i ∈ T) (hk : k ∈ T)
    (hs : InSet S G) (he : code (verts P) T S i=code (verts P) T S k) :
    loadOn Z (mixCut (shore (verts P) T i) (shore (verts P) T k)) < 2*t :=
  h.parity ht hh hi hk ((code_iff_stable.mp he).subset hs)
#print axioms Covered.difference
end ConstrainedForest.FG
