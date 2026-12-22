import GuardedSpan
/-! An edge leaving an internal span never leaves the path unless
it is charged to child losses. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)

variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {W L R : Strand I} {U V : Position I} {B : I.Cut}

variable {i j : Nat}

theorem Link.crossing_two (hl : q.Legal) (hu : InSet q.kids U)
    (ha : A ∈ U) (hb : B ∈ U) (hd : A ≠ B)
    (hx : e.across A = true) (hy : e.across B = true) :
    both (unite U) e.src e.dst = true := by
  have hs := up_sub (sub_unite ha)
  have ht := up_sub (sub_unite hb)
  apply Bool.and_eq_true _ _ |>.mpr
  rcases oriented_hits hl (hu _ ha) (hu _ hb) hd hx hy with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact ⟨hs _ h1,ht _ h2⟩
  · exact ⟨ht _ h1,hs _ h2⟩

theorem cheap_width (ht : ∀ i ∈ H.cheapLocal d M q, i.across A = true →
    both (unite W.flatten) i.src i.dst = true) :
    H.cheapDegree d M q A = H.widthOn d M q W A := by
  rw [cheapDegree,widthOn,track,rs_filter]
  apply rs_congr
  intro i hi
  cases hh : i.across A with
  | false => simp
  | true => simp [ht _ hi hh]
namespace Line
variable (w : H.Line d M xs q N W)
include w

theorem on_path (hl : q.Legal) (hi : H.goodGate d M q W i = true)
    (hj : H.goodGate d M q W j = true)
    (he : e ∈ H.cheapLocal d M q) (hx : e.across (unite (H.stretch d M q W i j)) = true) :
    both (unite W.flatten) e.src e.dst = true := by
  obtain ⟨A,ha,hx'⟩ := Link.union_child hx
  obtain ⟨B,hb,hd,hy⟩ := local_other hl (cheap_local he) hx'
  have hA := (w.stretch_sub hj i).incl _ ha
  have hg : Adj (H.cheapGraph d M q) A B :=
    kid_adj.mpr ⟨w.flat.incl _ hA,hb,hd,e,he,hx',hy⟩
  exact Link.crossing_two hl w.flat.incl hA (w.contained hi hj ha hg) hd hx' hy

theorem cheap_inside (hl : q.Legal) (hi : H.goodGate d M q W i = true)
    (hj : H.goodGate d M q W j = true) :
    H.cheapDegree d M q (unite (H.stretch d M q W i j)) =
    H.widthOn d M q W (unite (H.stretch d M q W i j)) :=
  cheap_width (fun _ he hx => w.on_path hl hi hj he hx)
end Line
end ConstrainedForest.Instance.TrailSystem
