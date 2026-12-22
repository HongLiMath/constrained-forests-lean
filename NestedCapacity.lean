import Partners
/-! Cut arithmetic for a block and a smaller block. An internal parent and direct landings from outside use disjoint capacity. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

theorem diff_sub_left (A B : I.Cut) : sub (diff A B) A :=
  fun _ hx => ((Bool.and_eq_true _ _).mp hx).1

theorem lift_difference (A D : I.Cut) (x : Node I.n) : up (diff A D) x=(up A x && !up D x) := by
  cases x <;> rfl

theorem diff_degree (hs : sub D A) : H.bar d M (diff A D)+2*H.arrival d M A D =
    H.bar d M A+H.bar d M D := by
  rw [←market_cut,←market_cut,←market_cut,arrival,←eval_mul,←eval_add,←eval_add]
  congr 1
  funext x y
  have h1 := up_sub hs x
  have h2 := up_sub hs y
  dsimp only [lands]
  rw [lift_difference,lift_difference]
  cases hx : up A x <;> cases hy : up A y <;> cases fx : up D x <;> cases fy : up D y <;>
    first | decide +kernel | grind

theorem Upstream.inclusion (g : Upstream r A) (h : H.Arena d M s)
    (hs : sub U V) (ht : sub V A) : H.sourceCut d M r U ≤ H.sourceCut d M r V := by
  have he := g.split (H:=H) (d:=d) (M:=M) (sub_trans hs ht)
    (sub_trans (diff_sub_left V U) ht) (disj_symm (diff_disjoint V U))
  rw [diff_union hs] at he
  exact (show ∀ x y z : Rat, z=x+y → 0 ≤ y → x ≤ z by intros;grind) _ _ _ he
    (h.source_nonneg _ _)

theorem Upstream.deduction (g : Upstream r A) (hs : sub D A) :
    H.sourceCut d M r D+H.sourceCut d M r (diff A D)=H.sourceCut d M r A := by
  rw [←g.split hs (diff_sub_left A D) (disj_symm (diff_disjoint A D)),diff_union hs]

theorem Arena.internal_parent (h : H.Arena d M s) (hs : sub r.top A) (hd : sub D A) :
    H.sourceCut d M r D+H.arrival d M A D ≤ H.bar d M D := by
  rw [sourceCut,arrival,←eval_add,←market_cut]
  apply rs_mono
  intro i hi
  apply Rat.mul_le_mul_of_nonneg_left _ ((h.placed.market_ok h.ready).nn i hi)
  dsimp only
  cases ho : r.owns i.x i.y with
  | false =>
    simp only [Bool.false_and,show ind false=0 by rfl,Rat.zero_add]
    apply ind_mono
    rw [lands_iff,bne_iff_ne]
    have h1 := up_sub hd i.x
    have h2 := up_sub hd i.y
    grind
  | true =>
    obtain ⟨hx,hy⟩ := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ho).1
    simp only [lands,up_sub hs _ hx,up_sub hs _ hy,Bool.true_and,Bool.not_true,Bool.and_false,
      Bool.false_or,show ind false=0 by rfl,Rat.add_zero]
    exact Rat.le_refl
end ConstrainedForest.Instance.TrailSystem
