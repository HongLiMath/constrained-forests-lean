import EscapeReduction
/-! With at most one endpoint in the second color, erasing that color requires no force and no endpoint surcharge. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (X : Fin 2 → I.Cut) (j : Key I) (f : Pin I → Color 2)

variable {H d M X j f} {k g : Key I} {p : Trail I} {s : I.Site} {y : I.Point}
    {c : Color 2} {z : ConstrainedForest.Links I.n} {Y : Fin 2 → I.Cut}
    {U V A B : I.Cut} {x r : I.Vertex} {u v b : Rat}

theorem erase_hue (X : Fin 2 → I.Cut) (hx : X 1 x=false) :
    hue (oneHue (I:=I) X 0) x=hue X x := by
  apply congrArg (fun p => (List.finRange 2).find? p)
  funext i
  have hh : i=0 ∨ i=1 := by omega
  rcases hh with rfl|rfl
  · rfl
  · exact hx.symm

theorem partial_equal (hr : H.Ready M) (ha : apart X)
    (hk : k ∈ H.starts d) (he : H.identified d k j)
    (hc : X 1 k.1=false ∨ X 1 k.2=false) (hs : hue X k.1=hue X k.2) :
    H.dye d M (oneHue X 0) j (.site k.1)=hue X k.1 := by
  rw [(dye_cover hr _ hk he).1]
  apply erase_hue
  rcases hc with hc|hc
  · exact hc
  apply Bool.eq_false_iff.mpr
  intro hx
  exact Bool.noConfusion (hc.symm.trans ((hue_iff ha).mp (hs.symm.trans
    ((hue_iff ha).mpr hx))))

theorem partial_miss (hr : H.Ready M) (ha : apart X)
    (hk : k ∈ H.starts d) (he : H.identified d k j)
    (hc : X 1 k.1=false ∨ X 1 k.2=false) :
    missesHue X (H.dye d M (oneHue X 0) j) k=false := by
  by_cases hs : hue X k.1=hue X k.2
  · have hv := partial_equal hr ha hk he hc hs
    apply no_miss hv
    rw [(dye_cover hr _ hk he).2]
    apply erase_hue
    rcases hc with hc|hc
    · apply Bool.eq_false_iff.mpr
      intro hx
      exact Bool.noConfusion (hc.symm.trans ((hue_iff ha).mp (hs.trans ((hue_iff ha).mpr hx))))
    exact hc
  unfold missesHue
  rw [decide_eq_false_iff_not,ink_one hs]
  apply Rat.not_lt.mpr
  obtain ⟨h1,h2⟩ := dye_cover hr (oneHue X 0) hk he
  rw [h1,h2]
  rcases hc with hc|hc
  · rw [erase_hue X hc,ink_same,Rat.zero_add];exact ink_le _ _
  rw [erase_hue X hc,ink_same,Rat.add_zero];exact ink_le _ _

theorem empty_track (hr : H.Ready M) (P : I.Cut) (G : Lines I)
    (z : ConstrainedForest.Links I.n) : M.need P G nil ≤ loadOn z nil := by
  have hh := (Trace.extends_min hr.solve.cut
    (show Trace.matchesAt P Pin.site nil (nil : BSet (Pin I)) from fun _ _ => rfl)
    (G:=G)).2.1
  have he : Trace.hits G nil=0 := rs_eq_zero fun _ _ => rfl
  have hf : loadOn z nil=0 := rs_eq_zero fun _ _ => Rat.zero_mul _
  rw [he] at hh
  rw [hf,Engine.need]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hh (Rat.le_of_lt I.copy_pos))
    (by rw [Rat.mul_zero];exact Rat.le_refl)
end ConstrainedForest.Instance.TrailSystem
