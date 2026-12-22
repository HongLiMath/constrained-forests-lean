import SideChoice
/-! Complementary fees depend only on the partition into the two
sides, regardless of the ordering inside either side. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)

variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {W L R : Strand I} {U V : Position I} {B : I.Cut}

theorem perm_unite {n : Nat} {U V : List (Planar.Mask n)} (h : U.Perm V) :
    unite U = unite V := by
  apply BSet.ext
  intro x
  simp only [in_unite,h.mem_iff]

theorem pair_perm {α : Type} {P : List α} {a b : α} (he : PairOrder P a b)
    (U V : List α) : (U ++ P ++ V).Perm ((U ++ [b]) ++ (V ++ [a])) := by
  have hp : P.Perm [b,a] := by
    rcases he with rfl|rfl
    · exact List.Perm.swap _ _ _
    · exact List.Perm.refl _
  have h1 := (List.Perm.refl U).append (hp.append (List.Perm.refl V))
  have h2 := (List.Perm.refl (U++[b])).append (List.perm_append_comm (l₁:=[a]) (l₂:=V))
  rw [List.append_assoc]
  apply h1.trans
  rw [List.append_assoc] at h2
  exact h2

theorem subfamily_perm {α : Type} {A U V : List α} (h : Subfamily A U) (he : U.Perm V) :
    Subfamily A V := ⟨he.nodup h.unique,fun _ ha => h.incl _ (he.mem_iff.mpr ha)⟩
namespace Line
variable (w : H.Line d M xs q N W)
include w

theorem perm_fees (hl : q.Legal) (he : W.flatten.Perm (U++V)) :
    H.gapFee d M q W U = H.gapFee d M q W V := by
  obtain ⟨hu,hv,hd⟩ := split_sub (subfamily_perm w.flat he)
  have hs := Disjoint_unions hl.toDivision hu.incl hv.incl hd
  unfold gapFee widthOn
  apply rs_congr
  intro i hi
  have ht := (on_track.mp hi).2
  rw [perm_unite he] at ht
  rw [Link.both_sides ht hs]

theorem split_side (hl : q.Legal) (he : W.flatten = U++V)
    (ha : A ∈ V) : disj (unite U) A := by
  have hd := (w.split_kids hl he).2.2
  intro i hi
  exact Bool.eq_false_iff.mpr fun hx => Bool.noConfusion ((hd i hi).symm.trans (sub_unite ha i hx))
end Line
end ConstrainedForest.Instance.TrailSystem
