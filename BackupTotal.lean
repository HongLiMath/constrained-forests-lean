import SuppressedMass
/-! All backup links together cost at most two hundred times the hierarchy error scale. -/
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

theorem backups_supported : Supported (verts H.P) (H.allBackups d M L a) := by
  intro i he
  obtain ⟨q,hq,hi⟩ := List.mem_flatMap.mp he
  have hr := (hidden_iff.mp hq).1
  have hs := (g.history.member _ hr).1
  obtain ⟨hx,hy⟩ := (g.backup_connector h hr).supports _ hi
  exact ⟨mem_verts.mpr (hs _ (mem_verts.mp hx)),mem_verts.mpr (hs _ (mem_verts.mp hy))⟩

theorem backups_debit (hf : H.TrailBound d) :
    rs (H.allBackups d M L a) (actualFee d) ≤
      3*rs (hiddenBook L a) Branch.weight + rs (hiddenBook L a) (H.kidExcess d M) +
      2*rs (hiddenBook L a) (fun q => H.localSpend d M q (Link.extraCost H d)) := by
  rw [allBackups,rs_flat,←rs_smul,←rs_smul,←rs_add,←rs_add]
  apply rs_mono
  intro q hq
  have hr := (hidden_iff.mp hq).1
  exact (show ∀ b w x c z : Rat, b ≤ w+2*x → 2*x ≤ 2*w+c+2*z → b ≤ 3*w+c+2*z by
    intros;grind) _ _ _ _ _ (g.backup_spend h hf hr) (g.ticket_local_upper h hr)

omit g h in
theorem ninety_mu : uPower 90 ≤ μ := hp_anti (show 64 ≤ 2200*90 by decide +kernel)

include hi
theorem backup_total (hf : H.TrailBound d) :
    rs (H.allBackups d M L a) (actualFee d) ≤ 200*μ*W := by
  have hw := Rat.le_of_lt hi.positive
  have hx := Rat.mul_le_mul_of_nonneg_right xi_mu hw
  have hj := Rat.le_trans (g.hidden_extra h)
    (Rat.le_trans (g.two_prices h hi).2.2.2 (Rat.mul_le_mul_of_nonneg_right ninety_mu hw))
  rw [Rat.mul_assoc]
  exact (show ∀ b w c e u v : Rat, 0 ≤ u → b ≤ 3*w+c+2*e → w ≤ 61*u → c ≤ 7*v →
    100*v ≤ u → e ≤ u → b ≤ 200*u by intros;grind)
    _ _ _ _ _ (ξ*W) (Rat.mul_nonneg (Rat.le_of_lt mu_spec.1) hw) (g.backups_debit h hf)
    (by rw [←Rat.mul_assoc];exact g.hidden_weight)
    (by rw [←Rat.mul_assoc];exact g.hidden_error h)
    (by rw [←Rat.mul_assoc];exact hx) hj
#print axioms backup_total

end Prepared
end ConstrainedForest.Instance.TrailSystem
