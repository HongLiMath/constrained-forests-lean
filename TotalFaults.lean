import MissingEnds
/-! A single orientation per group is dominated by the two directions tested before the representatives were sampled. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

open Paint
variable {colors₀ : Fin 2 → I.Cut} {r₁ r₂ w : Branch I.n} {y₀ y₁ : I.Vertex}

open Trades
variable {E E' : List (Rise I.n)} {m : Move I} {h₁ h₂ : Link I}

variable {π : Edge I.Vertex → Bool} {B₁ B₂ B₃ B₄ : Bid I} {m₁ m₂ : Law (Bid I)}

variable {σ σ' : Rise I.n → Bool} {U₀ V₀ : Bool → I.Cut}

variable {A₁ : Trades I (Branch I.n)} {op : Law (Move I)} {δ : Bool} {o₁ o₂ : Rise I.n}

variable {θ : Branch I.n → Rise I.n → Bool} {Ω : Branch I.n → Law (Move I)}

variable {ν : Law (Move I)} {P₀ : Move I → Bool}

variable {π' : Edge I.Vertex → Bool}

open GreedyPort
variable {x₁ x₂ y₂ z₁ z₂ : I.Vertex} {A' B' : I.Cut}

variable {D₀ : Gates I} {g g' : Fork I} {L₀ : List (Fork I)}

variable {D₁ : Gates I} {k₀ k₁ : Key I} {p₀ : Trail I} {y₃ : I.Vertex}

open FourWay
variable {a₀ : I.Cut} {Z₀ : Fin 2 → I.Cut}

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M)) (hn : ConvexRecovery N)
include t h

omit t in
theorem chosen_dir (A : I.Cut) (hl : H.lossMark d M L a r=false) :
    rs (H.atSource d L a r) (fun k => H.dirBill d k (A k.2)) ≤ uPower 30*r.p := by
  have hm : H.markFee d M L a r≤uPower 30*r.p :=
    Rat.not_lt.mp (of_decide_eq_false hl)
  apply Rat.le_trans _ hm
  unfold markFee sourceDir
  rw [←rs_add]
  apply (show ∀ x y z : Rat, 0≤y → x≤z → x≤y+z by intros;grind)
    _ _ _ (Prepared.gray_positive h r)
  apply rs_mono
  intro k hk
  have hu := h.placed.dir_nonneg (atSource_iff.mp hk).1 true
  have hv := h.placed.dir_nonneg (atSource_iff.mp hk).1 false
  cases A k.2
  · exact (show ∀ x y : Rat, 0≤x → y≤x+y by intros;grind) _ _ hu
  exact (show ∀ x y : Rat, 0≤y → x≤x+y by intros;grind) _ _ hv

theorem total_faults (A : I.Cut) (hr : r ∈ H.ordList L a)
    (hl : H.lossMark d M L a r=false) (m : H.HasPorts D₀) :
    rs (H.atSource d L a r) (fun k => H.faultBill d r D₀ k (A k.2))≤4000*uPower 30 := by
  have hp := t.ord_pos hr
  apply Rat.le_of_mul_le_mul_left _ hp
  rw [show r.p*(4000*uPower 30)=4000*(uPower 30*r.p) by grind]
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left (chosen_dir h A hl) (by decide +kernel))
  rw [←rs_smul,←rs_smul]
  exact rs_mono fun _ hk => m.bill_bound h.placed (atSource_iff.mp hk).1 hp _

omit t h in
theorem guest_faults (A : I.Cut) (D₀ : Gates I) (r : Branch I.n) (k : Key I) :
    I.copySize*changes (H.guests d k) (H.typePaint d r D₀ A k) ≤
    H.faultBill d r D₀ k (A k.2) := by
  unfold faultBill network
  rw [rs_append]
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt I.copy_pos)
  exact (show ∀ x y z : Rat, 0≤y → x≤z → x≤y+z by intros;grind) _ _ _
    (fault_sum _ _) (FourWay.guest_bound _ _)

omit t h in
theorem arrow_faults (A : I.Cut) (D₀ : Gates I) (r : Branch I.n) (k : Key I) :
    I.copySize*rs H.G (fun p => rs (H.arrows d k (A k.2) p)
      (faults (H.readings d r D₀ k (A k.2)))) ≤ H.faultBill d r D₀ k (A k.2) := by
  unfold faultBill network
  rw [rs_append,rs_flat]
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt I.copy_pos)
  exact (show ∀ x y : Rat, 0≤y → x≤x+y by intros;grind) _ _ (fault_sum _ _)

end Sampled
end ConstrainedForest.Instance.TrailSystem
