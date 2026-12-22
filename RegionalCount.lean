import TwoPerUnit
/-! Induction over unit score intervals counts at most 8800 colors without choosing an order of tied scores. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

open FG Sampled Planar
variable {R : Book I.n} {u w₀ : Branch I.n}
namespace Gathered
variable (g : H.Gathered d M L a S v x z R) (t : H.Sampled d M L a W S)
    (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M))
include g t h hi ht

omit g t h hi ht in
theorem partition_length {α : Type} (xs : List α) (p : α → Bool) :
    xs.length=(xs.filter p).length+(xs.filter fun x => !p x).length := by
  have he := rs_parts xs p fun _ => 1
  simp only [rs_const,Rat.mul_one] at he
  exact_mod_cast he

theorem unit_count (hp : R.Pairwise (fun q r => ¬H.SamePrefix d M L a S q r)) (n : Nat)
    (hu : ∀ r ∈ R, H.pathScore d M L a S v x r < (n:Rat)) :
    R.length ≤ 2*n := by
  induction n generalizing R with
  | zero =>
    cases R with
    | nil => simp
    | cons q R =>
      have he := hu _ List.mem_cons_self
      exact False.elim (Rat.not_lt.mpr (entry_nn h _ _ _) he)
  | succ n ih =>
    have hs : (↑(n+1):Rat)=(n:Rat)+1 := by rw [Rat.natCast_add];rfl
    simp only [hs] at hu
    let p := fun r => decide (H.pathScore d M L a S v x r < (n:Rat))
    have hl := ih (g.subset (Q:=R.filter p) (fun _ hh => (List.mem_filter.mp hh).1))
      (hp.filter p) (fun _ hh => of_decide_eq_true (List.mem_filter.mp hh).2)
    have hh := (g.subset (Q:=R.filter fun r => !p r) (fun _ he => (List.mem_filter.mp he).1))
    have hm := hh.two_per_unit t h hi ht (hp.filter _) (τ:=(n:Rat)) (by
      intro r hr
      obtain ⟨hr,hb⟩ := List.mem_filter.mp hr
      exact ⟨Rat.not_lt.mp (fun he => Bool.noConfusion
        ((Bool.not_eq_true' _).mp hb |>.symm.trans (decide_eq_true he))),hu _ hr⟩)
    have he := partition_length R p
    omega

theorem region_count (hp : R.Pairwise (fun q r => ¬H.SamePrefix d M L a S q r)) :
    R.length ≤ 8800 :=
  g.unit_count t h hi ht hp 4400 (fun _ _ => by
    rw [show (↑(4400:Nat):Rat)=4400 by decide +kernel]
    exact g.score_max t h hi _)
#print axioms region_count

end Gathered
end ConstrainedForest.Instance.TrailSystem
