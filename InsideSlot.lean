import LocalGate
/-! Internal slots have exactly their two path neighbors. Thus a
missing side of a non-bilateral slot is witnessed within the path. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)

variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {W L R : Strand I} {U V : Position I} {B : I.Cut}

theorem flanks {α : Type} [DecidableEq α] {X Y : List α} {a : α} {T : Graph α}
    (hd : (X++a::Y).Nodup) (he : follows T (X++a::Y) = true)
    (hX : X ≠ []) (hY : Y ≠ []) :
    ∃ b ∈ X, ∃ c ∈ Y, b ≠ c ∧ Adj T b a ∧ Adj T a c := by
  obtain ⟨U,b,rfl⟩ := split_last hX
  cases Y with
  | nil => contradiction
  | cons c Y =>
    have hn : b ≠ c := (List.nodup_append.mp hd).2.2 b (by simp) c (by simp)
    have ha : Adj T a c := follows_bridge he
    rw [List.append_assoc,List.singleton_append] at he
    exact ⟨b,by simp,c,List.mem_cons_self,hn,follows_bridge he,ha⟩
namespace Line
variable (w : H.Line d M xs q N W)
include w

theorem neighbors_inside (hw : W=L++P::R) (hL : L ≠ []) (hR : R ≠ [])
    (he : Adj (H.slotTree d M xs q N) P Q) : Q ∈ L ∨ Q ∈ R := by
  have hd := w.within.unique
  have ht := w.follows
  rw [hw] at hd ht
  obtain ⟨A,ha,B,hb,hn,h1,h2⟩ := flanks hd ht hL hR
  have hx := w.degree_two (parts_slot hw)
  rcases two_neighbors hx h1.symm h2 hn he with rfl|rfl
  · exact .inl ha
  · exact .inr hb

theorem gate (h : H.Placed d y) (hm : H.Ready M) (hl : q.Legal)
    (hw : W=L++P::R) (hL : L ≠ []) (hR : R ≠ [])
    (hp : H.twoSided d M xs q N P = false) : H.NarrowAt d M q W L P := by
  apply Classical.byContradiction
  intro hn
  apply Bool.noConfusion (hp.symm.trans (show H.twoSided d M xs q N P = true from ?_))
  apply bilateral_iff.mpr
  intro Q _ he
  cases hh : reaches (H.cheapGraph d M q) P Q with
  | true => rfl
  | false =>
    rcases w.neighbors_inside hw hL hR he with ht|ht
    · exact False.elim (hn (w.miss_left h hm hl hw ht he.symm hh))
    · exact False.elim (hn (w.miss_right h hm hl hw ht he hh))
end Line
end ConstrainedForest.Instance.TrailSystem
