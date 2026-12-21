import PieceOrder
/-! Solving for a crossing does not require extracting data from
an existential proof of linearity. Use only the two endpoint values. -/
set_option autoImplicit false
namespace ConstrainedForest.Piecewise
variable {i : Leg Rat} {f : Rat → Rat} {v : Rat}

def Straddles (x y v : Rat) := (x < v ∧ v < y) ∨ (y < v ∧ v < x)
def point (i : Leg Rat) (f : Rat → Rat) (v : Rat) := (interpolate i f).root v

theorem equal_slopes {m b x y : Rat} (h : x < y) :
    (m*y+b-(m*x+b))/(y-x) = m := by
  have hp : 0 < y-x := by grind
  have he : (m*y+b-(m*x+b))/(y-x)*(y-x) = m*y+b-(m*x+b) :=
    Rat.div_mul_cancel (Rat.ne_of_gt hp)
  have hg : (m*y+b-(m*x+b))/(y-x)*(y-x) = m*(y-x) := by rw [he]; grind
  exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [hg]; exact Rat.le_refl) hp)
    (Rat.le_of_mul_le_mul_right (by rw [hg]; exact Rat.le_refl) hp)

theorem Linear.interpolate_eq (hf : Linear i f) (hi : i.x < i.y) :
    Matches i f (interpolate i f) := by
  obtain ⟨l,hl⟩ := hf
  have hn := Rat.le_of_lt hi
  have hm : (f i.y - f i.x)/(i.y-i.x) = l.m := by
    rw [hl _ ⟨hn,Rat.le_refl⟩,hl _ ⟨Rat.le_refl,hn⟩]
    exact equal_slopes hi
  intro t ht
  unfold interpolate
  rw [hl t ht,hm,hl _ ⟨Rat.le_refl,hn⟩]
  unfold Line.val; dsimp; grind

theorem Linear.solve (hf : Linear i f) (hi : i.x ≤ i.y) (hs : Straddles (f i.x) (f i.y) v) :
    i.x < point i f v ∧ point i f v < i.y ∧ f (point i f v) = v := by
  have hl : i.x < i.y := by
    apply Rat.not_le.mp; intro he
    rw [Rat.le_antisymm hi he] at hs
    unfold Straddles at hs; grind
  have he := hf.interpolate_eq hl
  unfold Straddles at hs
  rw [he _ ⟨Rat.le_refl,hi⟩,he _ ⟨hi,Rat.le_refl⟩] at hs
  obtain ⟨ha,hb,hc⟩ := Line.intersect hi hs
  exact ⟨ha,hb,(he _ ⟨Rat.le_of_lt ha,Rat.le_of_lt hb⟩).trans hc⟩

theorem Linear.unique (hf : Linear i f) (hi : i.x ≤ i.y)
    (hs : Straddles (f i.x) (f i.y) v) {x : Rat} (hx : On i x) (he : f x = v) :
    x = point i f v := by
  obtain ⟨h1,h2,h3⟩ := hf.solve hi hs
  obtain ⟨l,hl⟩ := hf
  rw [hl _ hx] at he
  rw [hl _ ⟨Rat.le_of_lt h1,Rat.le_of_lt h2⟩] at h3
  have hm : l.m ≠ 0 := by
    intro hn
    unfold Straddles at hs
    rw [hl _ ⟨Rat.le_refl,hi⟩,hl _ ⟨hi,Rat.le_refl⟩] at hs
    unfold Line.val at hs; rw [hn,Rat.zero_mul,Rat.zero_mul] at hs; grind
  have hh := he.trans h3.symm
  unfold Line.val at hh
  have hc : l.m * (x-point i f v) = 0 := by grind
  have hd : x - point i f v = 0 := (Rat.mul_eq_zero.mp hc).resolve_left hm
  grind
end ConstrainedForest.Piecewise
