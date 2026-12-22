import PTRatSize
import PTState
/-! Controlling a table of rationals with one common denominator. The available exponent depends linearly on the bit length of the whole table. -/
set_option autoImplicit false
namespace ConstrainedForest.PT
variable {X : Scope} {d k l : Nat} {x y : Rat}
theorem OnGrid.one (s : Scale d k) : OnGrid d k 1 :=
  ⟨d,by rw [Int.natAbs_natCast]; exact s.small,by rw [Rat.one_mul,Rat.intCast_natCast]⟩

theorem OnGrid.double (h : OnGrid d k x) : OnGrid d (k+1) (x*2) := by
  rw [show x*2=x+x by grind]
  exact h.add h

theorem OnGrid.half (h : OnGrid d k x) : OnGrid (d*2) (k+1) (x/2) := by
  obtain ⟨a,ha,hx⟩ := h
  refine ⟨a,Nat.le_trans ha (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)),?_⟩
  rw [Rat.natCast_mul,Rat.natCast_ofNat,Rat.mul_comm (d:Rat),← Rat.mul_assoc,
    Rat.div_mul_cancel (by decide : (2:Rat) ≠ 0),hx]

theorem OnGrid.timesRate (h : OnGrid d k x) (hy : y=0 ∨ y=1 ∨ y=2) : OnGrid d (k+1) (x*y) := by
  rcases hy with rfl|rfl|rfl
  · rw [Rat.mul_zero]; exact .zero _ _
  · rw [Rat.mul_one]; exact h.mono (Nat.le_succ _)
  exact h.double

theorem OnGrid.overRate (h : OnGrid d k x) (hy : y=0 ∨ y=1 ∨ y=2) :
    OnGrid (d*2) (k+1) (x/y) := by
  rcases hy with rfl|rfl|rfl
  · rw [Rat.div_def,Rat.inv_zero,Rat.mul_zero]; exact .zero _ _
  · rw [Rat.div_def,show (1:Rat)⁻¹ = 1 by decide +kernel,Rat.mul_one]; exact h.enlarge Scale.two
  exact h.half

theorem OnGrid.adjust (h : OnGrid d k x) (g : OnGrid d k y)
    {r t : Rat} (hr : r=0 ∨ r=1 ∨ r=2) (ht : t=0 ∨ t=1 ∨ t=2) :
    OnGrid (d*2) (k+3) (x-(if y=0 then 0 else y/r)*t) := by
  have hv : OnGrid (d*2) (k+1) (if y=0 then 0 else y/r) := by
    split
    · exact .zero _ _
    exact g.overRate hr
  exact ((h.enlarge Scale.two).mono (Nat.le_succ _)).sub (hv.timesRate ht)

def GridFor (k : Nat) (P : Rat → Prop) :=
  ∃ d, Scale d k ∧ ∀ x, P x → OnGrid d k x

theorem GridFor.mono {P Q : Rat → Prop} (h : GridFor k P) (he : k ≤ l) (hp : ∀ x, Q x → P x) :
    GridFor l Q := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd.mono he,fun x hx => (h x (hp x hx)).mono he⟩

theorem GridFor.arr (s : List Rat) : GridFor (PT.arr Word.frac s).size (fun x => x ∈ s) := by
  induction s with
  | nil => exact ⟨1,Scale.one.mono (Nat.zero_le _),by simp⟩
  | cons x s ih =>
    obtain ⟨e,he,h⟩ := ih
    rw [arr_cons,Word.size]
    refine ⟨x.den*e,((Scale.den x).mul he).mono (Nat.le_succ _),?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ((OnGrid.self _).enlarge he).mono (Nat.le_succ _)
    exact ((h y hy).extend (Scale.den x)).mono (Nat.le_succ _)

theorem FitsOn.rat {n : X.dom → Nat} (h : Limited X n) :
    FitsOn (kRat X) (fun i x => rsize x ≤ n i) :=
  ⟨Codec.rat X,_,h,fun _ _ hx => hx⟩

theorem FitsOn.grid {n : X.dom → Nat} (h : Limited X n) :
    FitsOn (kRat X) (fun i x => ∃ d, Scale d (n i) ∧ OnGrid d (n i) x) := by
  apply (FitsOn.rat ((h.add h).add (.const X 4))).weaken
  rintro _ _ ⟨_,hd,hx⟩
  exact hx.bits hd
end ConstrainedForest.PT
