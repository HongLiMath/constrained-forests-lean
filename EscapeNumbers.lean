import EscapeBalance
/-! Exact arithmetic for averaging over all 64 thresholds. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal
variable {x y z u v r t a b c : Rat} {i j k : Nat}

theorem fraction_scale (k l : Rat) (hl : 0 < l) (v : Rat) :
    l*((k/l)*v)=k*v := by
  rw [←Rat.mul_assoc,Rat.mul_comm l (k/l),Rat.div_mul_cancel (Rat.ne_of_gt hl)]

theorem escape_numbers {w p d₀ : Rat} (hw : 0 < w) (hz : gap z w ≤ 62*μ*w)
    (ha : a ≤ 13*z + 64*(uPower 20*w)) (hb : b ≤ 64*((1/1000)*z))
    (hc : x ≤ a + 64*((6/10000)*w+(1/128)*z) + b + 64*((1/1000000)*w) +
      ((51/100)*x+64*(2*(uPower 20*w))) + 64*p) (hp : p ≤ uPower 35*w)
    (hd : d₀=(44/100)*w) :
    x < 64*d₀ := by
  have hx := Rat.le_of_lt hw
  have h1 := Rat.mul_le_mul_of_nonneg_right mu_minute hx
  have h2 := Rat.mul_le_mul_of_nonneg_right (up_tiny (j:=20) (by decide)) hx
  have h3 := Rat.mul_le_mul_of_nonneg_right (up_anti (show 20≤35 by decide)) hx
  rw [Rat.one_mul,Rat.mul_assoc] at h1 h2
  rw [gap_le] at hz
  have h4 := fraction_scale 1 1000 (by decide +kernel) z
  have h5 := fraction_scale 6 10000 (by decide +kernel) w
  have h6 := fraction_scale 1 128 (by decide +kernel) z
  have h7 := fraction_scale 1 1000000 (by decide +kernel) w
  have h8 := fraction_scale 51 100 (by decide +kernel) x
  have h9 := fraction_scale 44 100 (by decide +kernel) w
  exact (show ∀ w z m u a b r s t y g l x p : Rat,
    0 < w → z-w≤62*m → 1000000000*m≤w → 1000000000*u≤w →
    a≤13*z+64*u → b≤64*r → p≤u → x≤a+64*(s+t)+b+64*y+(g+64*(2*u))+64*p →
    1000*r=1*z → 10000*s=6*w → 128*t=1*z → 1000000*y=1*w →
    100*g=51*x → 100*l=44*w → x<64*l by intros;grind)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw (by rw [←Rat.mul_assoc];exact hz.1) h1 h2 ha hb
      (Rat.le_trans hp h3) hc h4 h5 h6 h7 h8 (hd ▸ h9)
end ConstrainedForest.Instance.TrailSystem
