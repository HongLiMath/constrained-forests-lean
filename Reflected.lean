import TileFacts
import Clipped
/-! A potential increasing from the first terminal toward the
midpoint and reflected there. Its total increment is twice its cap. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal
variable {a b c e l u v x y z k : Rat} {F : Rat → Rat}

def reflect (c k : Rat) (F : Rat → Rat) (u x : Rat) :=
  if u ≤ c/2 then F x else 2*k-F x
theorem reflect_start (h : 0 ≤ c) (F : Rat → Rat) (k x : Rat) : reflect c k F 0 x = F x := by
  have := twice_half c
  exact if_pos (by grind)
theorem reflect_stop (h : 0 < c) (F : Rat → Rat) (k x : Rat) : reflect c k F c x = 2*k-F x := by
  have := twice_half c
  exact if_neg (by grind)

theorem Heights.mid (h : Heights c e u x) (he : u = c/2) : c/2-e ≤ x := by
  have hm := h.lower
  have := twice_half c
  unfold least at hm; split at hm <;> grind

theorem reflect_right (h : Heights c e u x) (hs : c/2 ≤ u)
    (hk : ∀ z, c/2-e ≤ z → F z = k) : reflect c k F u x = 2*k-F x := by
  unfold reflect
  split
  next hl =>
    rw [hk _ (h.mid (Rat.le_antisymm hl hs))]
    grind
  rfl

theorem Positioned.change (h : Positioned c u v l) (hx : Heights c e u x) (hy : Heights c e v y)
    (hk : ∀ z, c/2-e ≤ z → F z = k) :
    reflect c k F v y - reflect c k F u x =
      if v ≤ c/2 then F y - F x else F x - F y := by
  by_cases hh : v ≤ c/2
  · rw [reflect,reflect,if_pos hh,if_pos (Rat.le_trans h.order hh),if_pos hh]
  · have hu := h.side.resolve_left hh
    rw [reflect_right hy (Rat.le_trans hu h.order) hk,reflect_right hx hu hk,if_neg hh]
    grind

def outsideHeight (a b k x : Rat) := least x k - clipped a b x

theorem least_step (he : x ≤ y) (k : Rat) :
    least x k ≤ least y k ∧ least y k - least x k ≤ y-x := by
  unfold least
  split <;> split <;> grind

theorem outside_step (hab : a ≤ b) (hk : b ≤ k) (he : x ≤ y) :
    outsideHeight a b k x ≤ outsideHeight a b k y ∧
      variationBand a b x y + (outsideHeight a b k y - outsideHeight a b k x) ≤ y-x := by
  obtain ⟨hl,hg⟩ := least_step he k
  have hx := (clip_step hab hl).2
  rw [clip_cap hab hk,clip_cap hab hk] at hx
  rw [outsideHeight,outsideHeight,variationBand,gap,if_pos (clip_step hab he).1]
  grind

theorem outside_gap (hab : a ≤ b) (hk : b ≤ k) (x y : Rat) :
    variationBand a b x y + gap (outsideHeight a b k x) (outsideHeight a b k y) ≤ gap x y := by
  by_cases he : x ≤ y
  · obtain ⟨hm,hn⟩ := outside_step hab hk he
    rw [gap,if_pos hm,gap,if_pos he]
    exact hn
  · have hf := Rat.le_of_lt (Rat.not_le.mp he)
    obtain ⟨hm,hn⟩ := outside_step hab hk hf
    rw [gap_comm x y,gap_comm,gap,if_pos hm,gap,if_pos hf]
    rw [variationBand,gap_comm (clipped a b x)]
    exact hn

theorem outside_zero (ha : 0 ≤ a) (hk : 0 ≤ k) (b : Rat) : outsideHeight a b k 0 = 0 := by
  rw [outsideHeight,least,if_pos hk,clip_zero b ha]
  grind
theorem outside_cap (hab : a ≤ b) (hk : b ≤ k) (hx : k ≤ x) :
    outsideHeight a b k x = k - (b-a) := by
  rw [outsideHeight,clip_full hab (Rat.le_trans hk hx),least]
  split
  next he => rw [Rat.le_antisymm he hx]
  rfl

theorem Positioned.variation (h : Positioned c u v l) (hx : Heights c e u x) (hy : Heights c e v y)
    (hab : a ≤ b) (hb : b ≤ c/2-e) (hg : gap x y = l) :
    let F := reflect c (c/2-e-(b-a)) (outsideHeight a b (c/2-e))
    variationBand a b x y + (F v y - F u x) ≤ l := by
  dsimp only
  rw [h.change hx hy (fun _ ht => outside_cap hab hb ht),← hg]
  have hh := outside_gap hab hb x y
  apply Rat.le_trans _ hh
  apply Rat.add_le_add_left.mpr
  have hgap := gap_le.mp (Rat.le_refl (a:=gap (outsideHeight a b (c/2-e) x) (outsideHeight a b (c/2-e) y)))
  split
  · exact hgap.2
  · exact hgap.1
end ConstrainedForest
