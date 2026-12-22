import QuietTile
/-! Compare a green trail with its prescribed pair. All other trails
pay for their entire internal variation. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem.Palette
open Paint Kruskal
variable {I : Instance} {β : Type}
    (A : Palette I β) (H : I.TrailSystem) (d : Table I.n)
    (p : Trail I) (w : β → β → Rat)

def damageAt (j : Key I) :=
  match label (I:=I) p with
  | none => 0
  | some k => ind (H.green d j p && A.miss j k)
def damage := rs (H.groups d) (A.damageAt H d p)
def score := rs (H.tiles d p) (tileScore p w (A.physical H d))
theorem damageAt_nn (j : Key I) : 0 ≤ A.damageAt H d p j := by
  unfold damageAt; split
  · exact Rat.le_refl
  · exact ind_nonneg _
theorem damage_nn : 0 ≤ A.damage H d p :=
  rs_nonneg (fun _ _ => A.damageAt_nn _ _ _ _)

variable {A H d p w} {j k : Key I} {y : I.Point}
theorem damage_ge (hj : j ∈ H.groups d) (hg : H.green d j p = true)
    (hk : label (I:=I) p = some k) : ind (A.miss j k) ≤ A.damage H d p := by
  have he := rs_ge (f:=A.damageAt H d p) (fun _ _ => A.damageAt_nn _ _ _ _) hj
  rw [damageAt,hk,hg] at he
  exact he

variable [DecidableEq β] (h : A.Fits H d w) (hw : Test w) (hc : H.Placed d y) (hp : p ∈ H.G)
include h hc hp
theorem Fits.quiet_path (hg : H.anyGreen d p = false) :
    A.score H d p ink ≤ A.total H d p := by
  apply rs_mono
  intro q hq
  apply h.quiet hc hp hq
  intro r he
  have ht := (retained_iff.mp (splitter_found he).1).1
  exact Bool.eq_false_iff.mpr (fun hr => Bool.noConfusion
    (hg.symm.trans (List.any_eq_true.mpr ⟨_,ht,hr⟩)))

include hw
theorem Fits.green_path (hj : j ∈ H.groups d) (hg : H.green d j p = true)
    (hk : label (I:=I) p = some k) :
    A.score H d p w ≤ w (A.terminal k.1) (A.terminal k.2) +
      5*A.total H d p + 3*A.damage H d p := by
  obtain ⟨hr,ho,hn⟩ := green_iff.mp hg
  have hj' := retained_iff.mpr ⟨hj,hr⟩
  obtain ⟨ht,r,he,hi⟩ := own_iff.mp ho
  have hh := Option.some.inj (he.symm.trans hk)
  subst r
  have hs := mem_starts.mpr ⟨p,hp,ht,hk⟩
  have ha := hc.key_terms (start_key hs)
  have hx := hw.excursion (hc.tile_route hp hk) (A.physical H d) (A.inner j)
    (S:=fun v => H.sector d v = some j) (u:=H.breaksTile d j p) (D:=A.charge H d p)
    (by simp [hc.terminal_sector ha.2]) (fun q hq => hc.breaks_iff hp hq hj')
    (fun v hv => by rw [physical,hv,region])
    (fun _ hq hu => h.quiet hc hp hq (without_crossing hc hp hj hg hu))
    (fun _ _ => A.green_charge _ hj hg) hn
  rw [h.terminal hc ha.1,h.terminal hc ha.2] at hx
  have hu := h.ends j hj' k hs hi
  unfold Palette.ends at hu
  exact (show ∀ x a b m t e g : Rat, x ≤ a+b+5*t → a+b ≤ m+3*e → e ≤ g →
    x ≤ m+5*t+3*g by intros; grind) _ _ _ _ _ _ _ hx hu (damage_ge hj hg hk)
end ConstrainedForest.Instance.TrailSystem.Palette
