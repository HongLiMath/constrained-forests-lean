import PairCheck
/-! A coloring supported in a regular closed ball and constant on
strict subballs is suitable for the uniform core rule. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint Kruskal BSet
variable {I : Instance} {l : Nat} {X : Fin l → I.Cut}
    {H : I.TrailSystem} {d : Table I.n} {a b : I.Vertex} {t : Rat}

theorem Priced.ball_colors (h : H.Priced d) (ha : H.P a = true)
    (hc : ∀ i x, X i x = true → H.fineBott d a x ≤ t)
    (hs : ∀ i x y, H.P x = true → H.P y = true → H.fineBott d x y < t → X i x = X i y) :
    H.Monochrome d X := by
  intro j hj'
  have hj := group_key (retained_iff.mp hj').1
  obtain ⟨hu,hv⟩ := h.key_terms hj
  have hm := H.fine_ultra d h.nonneg
  by_cases he : H.fineBott d j.1 j.2 ≤ t
  · refine ⟨hue X j.1,?_⟩
    have move : ∀ x, H.P x = true → H.fineBott d j.1 x < H.fineBott d j.1 j.2 →
        hue X x = hue X j.1 := by
      intro x hx hz
      exact congrArg (List.find? · (List.finRange l))
        (funext fun i => (hs i _ _ hu hx (lt_le hz he)).symm)
    intro k hk hij
    have hk' := start_key hk
    obtain ⟨hx,hy⟩ := h.key_terms hk'
    have heq : Same (H.fineBott d) j.1 j.2 k.1 k.2 := h.symm hk' hj hij
    exact heq.2.elim (fun e => .inl (move _ hx e.1)) (fun e => .inr (move _ hy e.1))
  · refine ⟨none,?_⟩
    have move : ∀ z x, H.P z = true → H.P x = true →
        H.fineBott d j.1 j.2 ≤ H.fineBott d z a →
        H.fineBott d z x < H.fineBott d j.1 j.2 → hue X x = none := by
      intro z x hz hx hw hy
      cases eq : hue X x with
      | none => rfl
      | some i =>
        have hxi : X i x = true := List.find?_some (p:=fun j => X j x) eq
        have hax := le_lt (hc _ _ hxi) (Rat.not_le.mp he)
        rw [hm.symm ha hx] at hax
        exact False.elim (Rat.not_lt.mpr hw (hm.via hz hx ha hy hax))
    intro k hk hij
    have hk' := start_key hk
    obtain ⟨hx,hy⟩ := h.key_terms hk'
    have heq : Same (H.fineBott d) j.1 j.2 k.1 k.2 := h.symm hk' hj hij
    rcases hm.fork hu hv ha with hf | hf
    · exact heq.2.elim (fun e => .inl (move _ _ hu hx hf e.1))
        (fun e => .inr (move _ _ hu hy hf e.1))
    · exact heq.2.elim (fun e => .inr (move _ _ hv hy hf e.2))
        (fun e => .inl (move _ _ hv hx hf e.2))

theorem coarse_pos_inv (hn : Nonneg H.P d)
    (ha : H.P a = true) (hb : H.P b = true) (hp : 0 < H.coarseBott d a b) :
    0 < bott H.P d a b := by
  apply Rat.not_le.mp
  intro hf
  have he := Rat.le_antisymm hf (bott_nonneg hn ha hb)
  rw [coarseBott,he,H.coarse_zero'] at hp
  exact Rat.not_lt.mpr Rat.le_refl hp

theorem regular_closed {x : I.Vertex} (hn : Nonneg H.P d)
    (ha : H.P a = true) (hb : H.P b = true) (hx : H.P x = true)
    (hp : 0 < H.coarseBott d a b) (hr : H.inBuffer d (bott H.P d a b) = false)
    (he : H.coarseBott d a x ≤ H.coarseBott d a b) :
    H.fineBott d a x ≤ H.fineBott d a b := by
  by_cases eq : H.coarseBott d a b ≤ H.coarseBott d a x
  · have hf := H.regular_fine d (coarse_pos_inv hn ha hb hp)
      (coarse_pos_inv hn ha hx (lt_le hp eq)) hr (Rat.le_antisymm eq he)
    unfold fineBott; rw [hf]; exact Rat.le_refl
  · exact Rat.le_of_lt (H.child_nested d hn ha hb ha hx (Rat.not_le.mp eq))

theorem Priced.regular_colors (h : H.Priced d)
    (ha : H.P a = true) (hb : H.P b = true) (hp : 0 < H.coarseBott d a b)
    (hr : H.inBuffer d (bott H.P d a b) = false)
    (hc : ∀ i x, X i x = true → H.P x = true ∧ H.coarseBott d a x ≤ H.coarseBott d a b)
    (hs : ∀ i x y, H.P x = true → H.P y = true →
      H.coarseBott d x y < H.coarseBott d a b → X i x = X i y) :
    H.Monochrome d X := by
  refine h.ball_colors (t:=H.fineBott d a b) ha ?_ ?_
  · intro i x hx
    obtain ⟨hx',he⟩ := hc i x hx
    exact regular_closed h.nonneg ha hb hx' hp hr he
  · intro i x y hx hy he
    exact hs i x y hx hy (H.regular_child d h.nonneg ha hb hx hy
      (coarse_pos_inv h.nonneg ha hb hp) hr he)
end ConstrainedForest.Instance.TrailSystem
