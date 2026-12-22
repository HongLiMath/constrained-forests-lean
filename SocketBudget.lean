import TileBudget
/-! If both outer hooks are uncut, their terminal colors agree.
The inner hook then resolves the mismatch unless the whole port was charged. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem.Palette
open Paint Kruskal
variable {β : Type} [DecidableEq β]

theorem compare_port {x y a b c : β} {f : Bool}
    (h : f = true ∨ (a = b → c = a)) :
    ink x y ≤ ink x a + ink x b + ink y c + ind f := by
  have hn := ink_nn x a
  have hm := ink_nn x b
  have ht := ink_nn y c
  have hl := ink_le x y
  rcases h with h|h
  · rw [h,ind_true]; grind
  have hz := ind_nonneg f
  by_cases he : a=b
  · have hh := ink_tri x a y
    rw [ink_comm a y,← h he] at hh
    grind
  by_cases hx : x=a
  · rw [ink_one (show x ≠ b by grind)]; grind
  · rw [ink_one hx]; grind

variable {I : Instance} {A : Palette I β} {H : I.TrailSystem} {d : Table I.n}
    {p : Trail I} {q : Tile I} {j : Key I} {y : I.Point} {w : β → β → Rat}
    (h : A.Fits H d w) (hc : H.Placed d y) (hp : p ∈ H.G) (hq : q ∈ H.tiles d p)
include h hc hp hq
theorem Fits.foreign (he : H.splitter d p q = some j) (hg : H.green d j p = false) :
    ink (A.outer (H.socket d j p q)) (A.inner j (H.socket d j p q)) ≤ A.socketBill H d p q := by
  obtain ⟨hr,hb⟩ := splitter_found he
  obtain ⟨hj,ht⟩ := retained_iff.mp hr
  have hh : H.hooked d j p q = true := by
    rw [green,ht,Bool.true_and] at hg
    exact hooked_iff.mpr ⟨ht,hg,hb⟩
  obtain ⟨hk,hi,_⟩ := hc.contacts_spec hp hj hq hb
  have hs := hc.key_terms (start_key hk)
  refine Rat.le_trans (b:=A.onSocket H d p q j) ?_
    (rs_ge (fun _ _ => A.onSocket_nn _ _ _ _ _) hj)
  simp only [onSocket,hooksAt,hh,if_true,Bool.false_eq_true,if_false,changes,rs_cons,rs_nil,
    Rat.add_zero,ind_true,Rat.mul_one,line,hookAt,h.fixed _ hs.1,h.fixed _ hs.2]
  exact compare_port (h.port _ hr _ hk hi)

omit h hc hp hq in
theorem ink_chain {x y u v : β} {r s t : Rat}
    (hx : ink x u ≤ r) (hy : ink v y ≤ s) (hu : ink u v ≤ t) :
    ink x y ≤ r+s+t := by
  have := ink_tri x u y
  have := ink_tri u v y
  grind
end ConstrainedForest.Instance.TrailSystem.Palette
