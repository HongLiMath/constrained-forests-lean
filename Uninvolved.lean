import SharedCell
/-! Every unrelated source admits a constant background color on its principal groups. -/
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
include t h hi

theorem distant_free (hj : j ∈ levels) (ho : o ∈ H.inbox d M L a j S r)
    (hd : o' ∈ H.inbox d M L a j S r) (hn : o≠o') (hu : sub U o.child) (hv : sub V o'.child)
    (hq : q ∈ H.sourceBook L a) (hr : q≠r) (ha : ¬sub q.top o.child) (hb : ¬sub q.top o'.child) :
    H.sourcePaint d M L a (duo U V) q≤0 := by
  apply t.prepared.paint_uniform h (c:=none)
  intro x z hx
  have hh := (ordinary_iff.mp (in_ord ho)).1
  by_cases hy : U x=true ∨ V x=true
  · right
    have h₁ : U z=false := by
      apply Bool.eq_false_iff.mpr
      intro hz
      rcases hy with hy|hy
      · exact ha (t.joined.block_owner (post_bright (retained_post (in_kept ho))).block
          hq hx (hu _ hy) (hu _ hz))
      exact hr (t.joined.unique_owner hq hh hx
        (t.opposing_owner h hi hj hd ho (Ne.symm hn) (hv _ hy) (hu _ hz)))
    have h₂ : V z=false := by
      apply Bool.eq_false_iff.mpr
      intro hz
      rcases hy with hy|hy
      · exact hr (t.joined.unique_owner hq hh hx (t.opposing_owner h hi hj ho hd hn (hu _ hy) (hv _ hz)))
      exact hb (t.joined.block_owner (post_bright (retained_post (in_kept hd))).block
        hq hx (hv _ hy) (hv _ hz))
    exact duo_none h₁ h₂
  exact .inl (duo_none (Bool.eq_false_iff.mpr (fun h => hy (.inl h)))
    (Bool.eq_false_iff.mpr (fun h => hy (.inr h))))

theorem rest_sub (hj : j ∈ levels) (ho : o ∈ H.inbox d M L a j S r)
    (hd : o' ∈ H.inbox d M L a j S r) (hn : o≠o') (hu : sub U o.child) (hv : sub V o'.child) :
    H.restPaint d M L a r (duo U V) ≤
    H.blockPaint d M L a (duo U V) o.child+H.blockPaint d M L a (duo U V) o'.child := by
  rw [restPaint,without,rs_filter,blockPaint,blockPaint,branchSum,branchSum,←rs_add]
  apply rs_mono
  intro q hq
  have hp : 0≤H.sourcePaint d M L a (duo U V) q := rs_nonneg (fun _ _ => H.paint_nn _ _ _ _)
  have hl := Rat.mul_le_mul_of_nonneg_right (ind_le (decide (q≠r))) hp
  rw [Rat.one_mul] at hl
  by_cases ha : coveredBy q.top o.child=true
  · rw [if_pos ha]
    split
    · exact Rat.le_trans hl ((show ∀ a : Rat, 0≤a → a≤a+a by intros;grind) _ hp)
    rw [Rat.add_zero];exact hl
  rw [if_neg ha,Rat.zero_add]
  split
  · exact hl
  rename_i hb
  by_cases hr : q=r
  · simp [hr,Rat.zero_mul];exact Rat.le_refl
  exact Rat.le_trans hl (t.distant_free h hi hj ho hd hn hu hv hq hr
    (mt covered_iff.mpr ha) (mt covered_iff.mpr hb))

end Sampled
end ConstrainedForest.Instance.TrailSystem
