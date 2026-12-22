import BottomUp
/-! One normalized capacity specification for the common and stable passes. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open Planar BSet FG Strata
variable {n : Nat} {P A B D : Mask n} {V S U W : List (Mask n)} {G : FG.Graph (Mask n)}
    {L R : Book n} {p e t : Rat} {w : Mask n → Mask n → Rat} {h : Mask n → Rat}
    {tip ok : Mask n → Prop} {rule : Branch n → Prop} {q : Branch n} {k : Nat}

variable {z b : Rat} {K : Nat}

structure GoodDensity (h : Mask n → Rat) (w : Mask n → Mask n → Rat)
    (K : Nat) (b e t : Rat) (q : Branch n) : Prop where
  arity : q.kids.length ≤ K
  bound : h q.top ≤ 2+b
  total : rs q.kids (fun x => h x-2) ≤ b
  floor : 1-e ≤ density w q.kids
  room : Room w q.kids t

theorem child_bound (s : System V h w) (ht : rs V (fun x => h x-2) ≤ b)
    (ha : A ∈ V) : h A ≤ 2+b := by
  have hx := s.portion_excess (U:=[A]) ⟨by simp,one_in ha⟩
  simp only [rs_cons,rs_nil,Rat.add_zero] at hx
  grind

def Adequate (h : Mask n → Rat) (w : Mask n → Mask n → Rat)
    (p : Rat) (K : Nat) (b e t : Rat) (q : Branch n) :=
  q.p=p ∧ GoodDensity h w K b e t q

theorem Adequate.capped {q : Branch n} (hg : Adequate h w p K b e t q)
    (hs : System q.kids h w) :
    Capped p K (fun A => h A ≤ 2+b) q :=
  ⟨hg.1,hg.2.arity,hg.2.bound,fun _ ha => child_bound hs hg.2.total ha⟩

structure DenseData (P : Mask n) (h : Mask n → Rat) (w : Mask n → Mask n → Rat)
    (K : Nat) (z b e t : Rat) : Prop where
  system : ∀ V, Division P V → System V h w
  union : ∀ V, Division P V → ∀ S, Subfamily V S → cut h w S=h (unite S)
  top : h P ≤ 2+z
  slope : 0 ≤ t
  error : 0 ≤ e
  room : z+(K:Rat)*t ≤ e
  budget : (K:Rat)*z+(K:Rat)*(2*e) ≤ b

def DenseState (h : Mask n → Rat) (K : Nat) (e b : Rat) (V : List (Mask n)) :=
  V.length ≤ K ∧ account h e V ≤ b

namespace DenseData
variable (g : DenseData P h w K z b e t)
include g
theorem initial (hd : Division P V) (hk : V.length ≤ K) (hz : ∀ A ∈ V, h A ≤ 2+z)
    (hm : 2 ≤ V.length) : DenseState h K e b V := by
  have hs := g.system _ hd
  have hh := hs.total_nn hm
  rw [g.union _ hd _ ⟨hd.unique,whole _⟩,hd.united] at hh
  have hl := Rat.natCast_le_natCast.mpr hk
  have ht := g.top
  exact ⟨hk,Rat.le_trans (price_add
    (Rat.le_trans (System.child_sum hz) (Rat.mul_le_mul_of_nonneg_right hl (by grind)))
    (Rat.mul_le_mul_of_nonneg_right hl (by have := g.error; grind))) g.budget⟩
end DenseData
end ConstrainedForest.Cuts
