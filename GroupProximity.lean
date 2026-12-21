import Arms
/-! The two forms of the proximity lemma for different path groups. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal
theorem star_comparison {g p q x y z D f b c k : Rat}
    (h : (1-g)*(p+q) ≤ b+c+k) (h1 : b+c ≤ y) (h2 : k ≤ z+f) (h3 : f+D ≤ x) :
    D ≤ z+x+y-(1-g)*(p+q) := by grind

namespace Kruskal
variable {n : Nat} {P : BSet (Fin n)} {d : Table n}
    {f g : Fin n → Rat} {a b x y : Fin n} {l r u v z t : Rat}

theorem endpoint_star (hn : Nonneg P d) (hg : Profile P d g)
    (hk : Arms P g x y u v) (hc : Close P f g z)
    (ha : P a = true) (hp : f a + depth P f ≤ l+r)
    (h : Far (bott P d) t a x y) :
    depth P f ≤ z+(l+r)+(u+v)-(1-gammaCF)*(bott P d x y+t) := by
  have h1 := h.1
  have h2 := h.2
  rw [bott_sym hn ha hk.left] at h1
  rw [bott_sym hn ha hk.right] at h2
  have he := (triple_ge hn hk.left hk.right ha h1 h2).2
  have hs := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left he (Rat.le_of_lt discount_pos))
    (hg.star hk.left hk.right ha)
  exact star_comparison hs (price_add hk.fromLeft hk.fromRight) (hc a ha).2 hp

theorem arms_star (hn : Nonneg P d) (hg : Profile P d g)
    (hf : Arms P f a b l r) (hk : Arms P g x y u v) (hc : Close P f g z)
    (h : Apart (bott P d) t a b x y) :
    depth P f ≤ z+(l+r)+(u+v)-(1-gammaCF)*(bott P d x y+t) := by
  rcases h with h|h
  · exact endpoint_star hn hg hk hc hf.left hf.price_near_left h
  · exact endpoint_star hn hg hk hc hf.right hf.price_near_right h

theorem unequal_near (hn : Nonneg P d) (hg : Profile P d g)
    (hf : Arms P f a b l r) (hk : Arms P g x y u v) (hc : Close P f g z)
    (hp : bott P d x y < bott P d a b) :
    let p := bott P d a b
    let q := bott P d x y
    depth P f ≤ z + (l+r-p)+(u+v-q) + gammaCF*(p+q) := by
  have he := (ultrametric hn).apart_lower hf.left hf.right hk.left hk.right hp
  have aux : ∀ D z A B p q g : Rat, D ≤ z+A+B-(1-g)*(q+p) →
      D ≤ z+(A-p)+(B-q)+g*(p+q) := by intros; grind
  exact aux _ _ _ _ _ _ _ (arms_star hn hg hf hk hc he)

theorem equal_near_calc {D z A B p q g α : Rat} (hg : 0 < g) (ha : g ≤ α) (hp : 0 < p)
    (he : p = q) (h : D ≤ z+A+B-(1-g)*(q+(p-5*α*p))) :
    D ≤ z+(A-p)+(B-q)+6*α*(p+q) := by
  have h1 := Rat.mul_le_mul_of_nonneg_right ha (Rat.le_of_lt hp)
  have h2 := Rat.mul_nonneg (Rat.le_of_lt hg) (Rat.le_of_lt (Rat.mul_pos (lt_le hg ha) hp))
  have h3 := Rat.mul_pos hg hp
  subst q
  grind
end Kruskal

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) {d : Table I.n}
    {f g : I.Vertex → Rat} {a b x y : I.Vertex} {l r u v z : Rat}

def tolerance (d : Table I.n) (p q : Rat) :=
  (if p = q then 6*H.alpha d p else gammaCF)*(p+q)

theorem near_ordered (hn : Nonneg H.P d) (hg : Profile H.P d g)
    (hf : Arms H.P f a b l r) (hk : Arms H.P g x y u v) (hc : Close H.P f g z)
    (hp : 0 < bott H.P d a b) (hle : bott H.P d x y ≤ bott H.P d a b)
    (hd : ¬H.sameGroup d a b x y) :
    let p := bott H.P d a b
    let q := bott H.P d x y
    depth H.P f ≤ z+(l+r-p)+(u+v-q)+H.tolerance d p q := by
  dsimp only [tolerance]
  split
  next he =>
    have ha := H.far_tie d hn hf.left hf.right hk.left hk.right hp he hd
    exact equal_near_calc gamma_pos (H.alpha_range d _).1 hp he (arms_star hn hg hf hk hc ha)
  next he =>
    exact unequal_near hn hg hf hk hc (Rat.not_le.mp (fun hh => he (Rat.le_antisymm hh hle)))

theorem proximity (hn : Nonneg H.P d) (h1 : Profile H.P d f) (h2 : Profile H.P d g)
    (hf : Arms H.P f a b l r) (hk : Arms H.P g x y u v) (hc : Close H.P f g z)
    (hz : 0 ≤ z) (hp : 0 < bott H.P d a b) (hd : ¬H.sameGroup d a b x y) :
    let p := bott H.P d a b
    let q := bott H.P d x y
    depth H.P f ≤ 2*z+(l+r-p)+(u+v-q)+H.tolerance d p q := by
  by_cases he : bott H.P d x y ≤ bott H.P d a b
  · exact (show ∀ D z X Y E : Rat, 0 ≤ z → D ≤ z+X+Y+E → D ≤ 2*z+X+Y+E by intros; grind)
      _ _ _ _ _ hz (H.near_ordered hn h2 hf hk hc hp he hd)
  · have h := unequal_near hn h1 hk hf hc.symm (Rat.not_le.mp he)
    have hne : bott H.P d a b ≠ bott H.P d x y := by intro ht; exact he (ht ▸ Rat.le_refl)
    dsimp only [tolerance]
    rw [if_neg hne]
    exact (show ∀ D D' z X Y g p q : Rat, D ≤ z+D' → D' ≤ z+Y+X+g*(q+p) →
      D ≤ 2*z+X+Y+g*(p+q) by intros; grind) _ _ _ _ _ _ _ _
      (hc.shift ⟨a,hf.left⟩) h
end Instance.TrailSystem
end ConstrainedForest
#print axioms ConstrainedForest.Instance.TrailSystem.proximity
