import RegionTriple
/-! A prefix score counts incident exterior tree edges and a hundred times entering capacity. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def gates (G : Graph I.Vertex) (A U : I.Cut) :=
  rs G (fun i => ind (lands A U (some i.1) (some i.2)))
def entry (G : Graph I.Vertex) (A U : I.Cut) := gates G A U+100*H.arrival d M A U

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

open Prepared
variable {G : Graph I.Vertex}
variable {w : Hop I.n} {y' x' z' : I.Vertex} {l' j' : Key I}

omit t in
theorem entry_nn (G : Graph I.Vertex) (A U : I.Cut) :
    0 ≤ H.entry d M G A U := Rat.add_nonneg
      (rs_nonneg fun _ _ => ind_nonneg _) (Rat.mul_nonneg (by decide +kernel) (h.arrival_nn _ _))

omit t h in
theorem entry_add (hs : disj U V) :
    H.entry d M G A (cup U V)=H.entry d M G A U+H.entry d M G A V := by
  have he : gates G A (cup U V)=gates G A U+gates G A V := by
    rw [gates,gates,gates,←rs_add]
    apply rs_congr
    intro i _
    let x : Node I.n := some i.1
    let y : Node I.n := some i.2
    change ind (lands A (cup U V) x y)=ind (lands A U x y)+ind (lands A V x y)
    have hx := up_disj hs x
    have hy := up_disj hs y
    have hw : lands A (cup U V) x y = (lands A U x y || lands A V x y) := by
      apply Bool.eq_iff_iff.mpr
      simp only [lands_iff,up_cup,Bool.or_eq_true]
      grind
    rw [hw]
    cases hu : lands A U x y <;> cases hv : lands A V x y <;> first | decide +kernel | skip
    rw [lands_iff] at hu hv
    grind
  rw [entry,entry,entry,he,arrival_cup hs,Rat.mul_add]
  exact (show ∀ a b c d : Rat, a+b+(c+d)=a+c+(b+d) by intros;grind) _ _ _ _

omit t in
theorem entry_incr (hs : sub U V) :
    H.entry d M G A U ≤ H.entry d M G A V := by
  have he := entry_add (H:=H) (d:=d) (M:=M) (A:=A) (G:=G) (disj_symm (diff_disjoint V U))
  rw [diff_union hs] at he
  rw [he]
  exact (show ∀ a b : Rat, 0 ≤ b → a ≤ a+b by intros;grind) _ _ (entry_nn h _ _ _)

omit t h in
theorem entry_max (G : Graph I.Vertex) (A : I.Cut) :
    H.entry d M G A A=((openEdges G A).length:Rat)+100*H.bar d M A := by
  rw [entry,arrives_all,gates,openEdges,←rs_ind]
  congr 1
  apply rs_congr
  intro i _
  simp only [lands,up,straddles]
  cases A i.1 <;> cases A i.2 <;> rfl

omit t in
theorem light_entry (hs : sub U A) (he : H.entry d M G A U<1) :
    emptyPort G A U=true ∧ 100*H.arrival d M A U ≤ 1 := by
  have hh : 0 ≤ gates G A U := rs_nonneg (fun _ _ => ind_nonneg _)
  have hv := h.arrival_nn A U
  have hu := (show ∀ a b : Rat, 0 ≤ a → 0 ≤ b → a+100*b < 1 →
    a < 1 ∧ 100*b ≤ 1 by intros;grind) _ _ hh hv he
  refine ⟨(emptyPort_lands hs).mpr ?_,hu.2⟩
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro ht
  have hb := rs_ge (xs:=G) (f:=fun i => ind (lands A U (some i.1) (some i.2)))
    (fun _ _ => ind_nonneg _) hi
  dsimp only at hb
  rw [ht,ind_true] at hb
  exact Rat.not_lt.mpr hb hu.1

end Sampled
end ConstrainedForest.Instance.TrailSystem
