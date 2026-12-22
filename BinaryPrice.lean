import BinaryWitness
/-! Price of records counted over all levels, compared to the expected price of distinct credited hits. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def binaryPrice := rs (H.ordList L a) fun r =>
  rs (ascent (H.sourceBook L a) r) (H.binaryWeight d M L a j r S)*r.p
def regionPrice := rs (H.ordList L a) fun r =>
  rs (ascent (H.sourceBook L a) r) (H.regionWeight d M L a j r S)*r.p

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

omit t h in
theorem binary_unfold (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (L : Book I.n)
    (a : I.Cut → Bool) (S : Choice I) :
    rs levels (fun j => H.binaryPrice d M L a j S) =
    rs (H.ordList L a) (fun q => rs (ascent (H.sourceBook L a) q) (H.joint d M L a q S)*q.p) := by
  unfold binaryPrice joint
  rw [rs_swap]
  apply rs_congr
  intro q _
  rw [rs_mul,rs_swap]

omit h in
theorem ordinary_nn : 0 ≤ H.Wzero L a := by
  rw [Wzero]
  apply rs_nonneg
  intro r hr
  unfold sourceFace
  split
  next he => exact Rat.le_of_lt (t.ord_pos (ordinary_iff.mpr ⟨hr,he⟩))
  exact Rat.le_refl

include hi
theorem discounted_hit (hq : q ∈ H.ordList L a) :
    63*sigma0*(rs (ascent (H.sourceBook L a) q) (H.joint d M L a q S)*q.p) ≤
    64*((1-miss (rises (H.sourceBook L a)) (H.markedHit d M L a q S)
      (H.buyLaw d M L a S))*q.p) := by
  have hb := union_lower (fun o _ => h.buy_valid L a S o) (fun _ ho => t.quota_nn h ho)
    (fun _ ho => t.buy_hit h hi hq ho) (t.quota_cap h hq)
  rw [quota_total hq,←Rat.mul_assoc] at hb
  rw [←Rat.mul_assoc,←Rat.mul_assoc 64]
  exact Rat.mul_le_mul_of_nonneg_right hb (Rat.le_of_lt (t.ord_pos hq))

theorem binary_expected :
    63*sigma0*rs levels (fun j => H.binaryPrice d M L a j S) ≤
    64*rs (H.ordList L a) (fun q => (1-miss (rises (H.sourceBook L a))
      (H.markedHit d M L a q S) (H.buyLaw d M L a S))*q.p) := by
  rw [binary_unfold,←rs_smul,←rs_smul]
  exact rs_mono fun _ hq => t.discounted_hit h hi hq

theorem binary_joint (ht : I.Tested s.y (H.inkRows d M)) (hd : Nonneg H.P d)
    (hf : H.TrailBound d) (hc : H.Compared d C F (H.binaryTrial d M L a S)) :
    63*sigma0*rs levels (fun j => H.binaryPrice d M L a j S) ≤
      384*(H.baseGap d L a S C F + (2*buyCap*H.Wzero L a + 2*buyScale*H.Jex d M)) :=
  (show ∀ p a b c x y z : Rat, p ≤ 64*a → 6*b-c ≤ 6*x-a →
    c ≤ 6*(z+b) → x ≤ y → p ≤ 384*(z+y) by intros;grind)
    _ _ _ _ _ _ _ (t.binary_expected h hi) (t.selected_bound h)
      (t.binary_sale h hi ht hd hf hc) (t.buy_budget h)
#print axioms binary_joint

end Sampled
end ConstrainedForest.Instance.TrailSystem
