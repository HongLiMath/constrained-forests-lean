import BoundaryHit
/-! If one child misses a side, every crossing to that side uses
its mate. Moving the mate across the boundary complements that charge. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)

def lowGap (W : Strand I) (U : Position I) :=
    decide (H.gapFee d M q W U ≤ 1+ν)
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {W L R : Strand I} {U V : Position I} {B : I.Cut}

def PairOrder {α : Type} (P : List α) (a b : α) := P = [a,b] ∨ P = [b,a]
theorem PairOrder.left {α : Type} {P : List α} {a b : α} (h : PairOrder P a b) :
    a ∈ P := by rcases h with rfl|rfl <;> simp
theorem PairOrder.right {α : Type} {P : List α} {a b : α} (h : PairOrder P a b) :
    b ∈ P := by rcases h with rfl|rfl <;> simp

theorem only_carrier {α : Type} [DecidableEq α] {P Q : List α} {G : Graph α}
    (hp : P.length=2) (hh : reaches G P Q = false) :
    ∃ a b, PairOrder P a b ∧ ∀ x ∈ P, ∀ y ∈ Q, Adj G x y → x=a := by
  obtain ⟨a,b,rfl⟩ := length_pair hp
  have hn := Bool.eq_false_iff.mp hh
  rw [Ne,reaches_iff] at hn
  by_cases he : ∃ y ∈ Q, Adj G a y
  · refine ⟨a,b,.inl rfl,?_⟩
    intro x hx y hy hxy
    rcases (show x=a ∨ x=b by simpa using hx) with ha|hb
    · exact ha
    · exfalso
      apply hn
      intro i hi
      rcases (show i=a ∨ i=b by simpa using hi) with h1|h1
      · rwa [h1]
      · rw [h1,← hb]; exact ⟨y,hy,hxy⟩
  · refine ⟨b,a,.inr rfl,?_⟩
    intro x hx y hy hxy
    rcases (show x=a ∨ x=b by simpa using hx) with ha|hb
    · subst x; exact False.elim (he ⟨y,hy,hxy⟩)
    · exact hb

theorem gap_append (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n) (W : Strand I) (U : Position I) (A : I.Cut) :
    H.gapFee d M q W (U++[A]) = H.widthOn d M q W (cup (unite U) A) := by
  rw [gapFee,unite_append,unite_single]

theorem Placed.pick_side (h : H.Placed d y) (hm : H.Ready M)
    (hu : A ∈ H.unmarked d M xs q) (hd : disj (unite U) A)
    (ht : ∀ e ∈ H.track d M q W, e.across (unite U) = true → e.across A = true) :
    H.lowGap d M q W U = true ∨ H.lowGap d M q W (U++[A]) = true := by
  have he := Rat.le_trans (flip_fee (h.track_nn hm q W) hd ht)
    (Rat.le_trans (h.width_le hm q W A) (h.cheap_degree_le hm q A))
  have ha := (eligible_properties hu).2.2.2.1
  unfold Strata.excess at ha
  rw [lowGap,lowGap,decide_eq_true_iff,decide_eq_true_iff,gap_append,gapFee]
  exact (show ∀ a b c v : Rat, 0 < v → a+b ≤ c → c-2 ≤ v →
    a ≤ 1+v ∨ b ≤ 1+v by intros; grind) _ _ _ _ nu_pos he ha
end ConstrainedForest.Instance.TrailSystem
