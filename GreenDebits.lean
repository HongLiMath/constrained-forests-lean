import SolidPrice
/-! No duplicate charge between groups. Each green path pays once at its owning source. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s)
include g h

variable {f : Node I.n → Node I.n → Rat}
theorem green_debit (hp : p ∈ H.G)
    (hn : ∀ x y, 0 ≤ f x y)
    (hf : ∀ x z, q.owns (some x) (some z)=true → hue X x≠c → hue X z≠c →
      1 ≤ f (some x) (some z)) :
    rs (H.atSource d L a q) (fun j => H.greenBill d X c j p) ≤
      ind (q.owns p.src p.dst)*(χ + f p.src p.dst) := by
  by_cases hw : ∃ j ∈ H.atSource d L a q, H.green d j p=true
  · obtain ⟨j,hj,hg⟩ := hw
    have hd : (H.atSource d L a q).Nodup := h.placed.groups_nodup.filter _
    have he : ∀ i ∈ H.atSource d L a q, i ≠ j → H.greenBill d X c i p=0 := by
      intro i hi hh
      apply greenBill_zero
      exact Bool.eq_false_iff.mpr fun hg' => hh (h.placed.own_unique hp (atSource_iff.mp hi).1
        (atSource_iff.mp hj).1 (green_iff.mp hg').2.1 (green_iff.mp hg).2.1)
    obtain ⟨k,hk,hi,hk'⟩ := green_label hp hg
    obtain ⟨hx,hz⟩ := label_iff.mp hk'
    have ho := g.start_at h hj hk hi
    rw [rs_single hd hj he,hx,hz,ho,ind_true,Rat.one_mul,greenBill,hg,ind_true,Rat.one_mul]
    apply price_add Rat.le_refl
    rw [pathMiss,hk',hg]
    by_cases hc : hue X k.1=c ∨ hue X k.2=c
    · simp only [solid_miss hc,Bool.and_false,ind_false]
      exact hn _ _
    · exact Rat.le_trans (ind_le _) (hf _ _ ho (fun he => hc (.inl he)) (fun he => hc (.inr he)))
  · rw [rs_eq_zero (fun i hi => greenBill_zero
      (Bool.eq_false_iff.mpr fun hh => hw ⟨i,hi,hh⟩))]
    exact Rat.mul_nonneg (ind_nonneg _) (Rat.add_nonneg (Rat.le_of_lt chi_pos) (hn _ _))

omit g in
theorem trail_lower (hn : ∀ x y, 0 ≤ f x y) :
    I.copySize*rs H.G (fun p => f p.src p.dst) ≤ evaluate (H.market d M) f := by
  rw [market_sum]
  exact (show ∀ x y z : Rat, 0 ≤ x → 0 ≤ z → y ≤ x+y+z by intros;grind) _ _ _
    (Rat.mul_nonneg H.extra_nonneg (hn _ _))
    ((h.placed.outer_table h.ready).valid.cost (fun _ _ _ _ => hn _ _))

end Prepared
end ConstrainedForest.Instance.TrailSystem
