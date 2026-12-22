import BestPaint
/-! Aligned and fully extended groups incur no endpoint or interface penalty. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (X : Fin 2 → I.Cut) (j : Key I) (f : Pin I → Color 2)

variable {H d M X j f} {k g : Key I} {p : Trail I} {s : I.Site} {y : I.Point}
    {c : Color 2} {z : ConstrainedForest.Links I.n} {Y : Fin 2 → I.Cut}
    {U V A B : I.Cut} {x r : I.Vertex} {u v b : Rat}

theorem green_label (hp : p ∈ H.G) (hg : H.green d j p=true) :
    ∃ k ∈ H.starts d, H.identified d k j ∧ label (I:=I) p=some k := by
  obtain ⟨hc,k,hk,he⟩ := own_iff.mp (green_iff.mp hg).2.1
  exact ⟨k,mem_starts.mpr ⟨p,hp,hc,hk⟩,he,hk⟩

theorem free_paint (hc : ∀ k ∈ H.starts d, H.identified d k j →
    hue X k.1=hue X k.2 → f (.site k.1)=hue X k.1)
    (hm : ∀ k ∈ H.starts d, H.identified d k j → missesHue X f k=false) :
    H.localPaint d X j f = I.copySize*changes (H.coreNetwork d j) f := by
  have he : rs H.G (H.pathMiss d X j f)=0 := by
    apply rs_eq_zero
    intro p hp
    unfold pathMiss
    cases hg : H.green d j p with
    | true =>
      obtain ⟨k,hk,hi,hl⟩ := green_label hp hg
      simp [hl,hm _ hk hi]
    | false => split <;> simp
  simp [localPaint,no_force hc,he,Rat.zero_mul,Rat.mul_zero]

theorem solid_free (M : Engine I) (hc : ∀ k ∈ H.starts d, H.identified d k j →
    hue X k.1=c ∨ hue X k.2=c) :
    H.paintPrice d M X j ≤ 0 := by
  have he := paint_min (H.solid_available d M X j c)
  rw [free_paint (fun k hk hi ht => by
    have := hc k hk hi
    grind) (fun k hk hi => solid_miss (hc _ hk hi)),changes_const,Rat.mul_zero] at he
  exact he

theorem site_both (hk : k ∈ H.starts d) (he : H.identified d k j) :
    H.sites d j k.1=true ∧ H.sites d j k.2=true :=
  ⟨sites_iff.mpr ⟨k,hk,he,Or.inl rfl⟩,sites_iff.mpr ⟨k,hk,he,Or.inr rfl⟩⟩

theorem dye_cover (hr : H.Ready M) (X : Fin 2 → I.Cut)
    (hk : k ∈ H.starts d) (he : H.identified d k j) :
    H.dye d M X j (.site k.1)=hue X k.1 ∧ H.dye d M X j (.site k.2)=hue X k.2 :=
  ⟨M.paint_fixed _ _ _ hr.solve.cut (site_both hk he).1,
   M.paint_fixed _ _ _ hr.solve.cut (site_both hk he).2⟩

theorem paint_table (hr : H.Ready M)
    (hc : ∀ i, M.need (H.sites d j) (H.coreNetwork d j) (X i) ≤ loadOn z (X i)) :
    H.paintPrice d M X j ≤ totalLoad (I:=I) X z := by
  apply Rat.le_trans (paint_min (H.full_available d M X j))
  rw [free_paint (fun k hk he _ => (dye_cover hr X hk he).1)
    (fun k hk he => no_miss (dye_cover hr X hk he).1 (dye_cover hr X hk he).2)]
  exact M.paint_cost _ _ _ hc
end ConstrainedForest.Instance.TrailSystem
