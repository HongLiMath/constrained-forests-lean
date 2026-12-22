import CreditEffect
/-! Each surviving path can pay for only one group when charging the hooks and the interfaces. -/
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

variable {J : List (Key I)} {Φ₀ : Key I → Trail I → Rat} {Φ : Key I → Pin I → Color 2}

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
theorem collar_rate (r : Branch I.n) (e : Link I) (he : e ∈ H.inventory d M) :
    0≤ind (e.localAt r)*(e.rate H*χ) :=
  Rat.mul_nonneg (ind_nonneg _) (Rat.mul_nonneg (rate_nn h.placed h.ready he) (Rat.le_of_lt chi_pos))

theorem collar_pay (r : Branch I.n) (hp : p₀ ∈ H.G) :
    rs (H.atSource d L a r) (fun k => I.copySize*(ind (H.green d k p₀)*χ)) ≤
      ind ((Link.path p₀).localAt r)*((Link.path p₀).rate H*χ) := by
  by_cases hu : ∃ k ∈ H.atSource d L a r, H.green d k p₀=true
  · obtain ⟨k,hk,ht⟩ := hu
    obtain ⟨hk',he⟩ := atSource_iff.mp hk
    have hd : (H.atSource d L a r).Nodup := h.placed.groups_nodup.filter _
    have hf := ((t.prepared.green_source h.placed.toPriced hk' hp ht).mpr he).1
    rw [rs_single hd hk,ht,ind_true,Rat.one_mul,(List.mem_filter.mp hf).2,ind_true,Rat.one_mul]
    · exact Rat.le_refl
    intro l hv hn
    have hc : H.green d l p₀≠true := fun hx => hn
      (h.placed.own_unique hp (atSource_iff.mp hv).1 hk' (green_iff.mp hx).2.1 (green_iff.mp ht).2.1)
    rw [Bool.eq_false_iff.mpr hc,ind_false,Rat.zero_mul,Rat.mul_zero]
  rw [rs_eq_zero]
  · exact collar_rate h r _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.mpr ⟨_,hp,rfl⟩)))
  intro k hk
  rw [Bool.eq_false_iff.mpr (fun he => hu ⟨_,hk,he⟩),ind_false,Rat.zero_mul,Rat.mul_zero]


theorem collar_total (hr : r ∈ H.ordList L a) :
    rs (H.atSource d L a r) (H.collar d) ≤ 2*χ := by
  have hm : H.nodeMass d M r≤2 :=
    (show ∀ x u : Rat, x≤1+u → u<1 → x≤2 by intros;grind) _ _ (t.rep_mass h hr).2
      (up_small (by decide +kernel))
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt chi_pos))
  unfold collar
  rw [nodeMass,←H.local_load,←rs_mul]
  simp only [←rs_smul]
  rw [rs_swap,localList,rs_filter,inventory,rs_cons,rs_append,rs_map]
  apply (show ∀ a b c d : Rat, a ≤ c → 0 ≤ b → 0 ≤ d → a ≤ b+(c+d) by intros;grind)
  · exact rs_mono fun _ hp => t.collar_pay h r hp
  · exact collar_rate h r _ List.mem_cons_self
  exact rs_nonneg fun _ he => collar_rate h r _
    (List.mem_cons_of_mem _ (List.mem_append_right _ he))

end Sampled
end ConstrainedForest.Instance.TrailSystem
