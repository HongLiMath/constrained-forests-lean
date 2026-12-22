import GateNumber
/-! At least one admissible cut among any ten consecutive internal
child indices. The two outermost slots are retained as guards. -/
set_option autoImplicit false
namespace ConstrainedForest
structure DenseGaps (n : Nat) (p : Nat → Bool) : Prop where
  range : ∀ i, p i = true → 2 ≤ i ∧ i+2 ≤ n
  dense : ∀ i, 2 ≤ i → i+11 ≤ n → ∃ j, i ≤ j ∧ j < i+10 ∧ p j = true

theorem window_four {α : Type} (W : List α) (t : Nat) (ht : t+5 ≤ W.length) :
    ∃ L U R, W=L++U++R ∧ L.length=t ∧ U.length=4 ∧ 0 < R.length := by
  refine ⟨W.take t,(W.drop t).take 4,(W.drop t).drop 4,?_,?_,?_,?_⟩
  · rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  · rw [List.length_take]; omega
  · rw [List.length_take,List.length_drop]; omega
  · rw [List.length_drop,List.length_drop]; omega

end ConstrainedForest
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {W L R : Strand I} {U V : Position I} {B : I.Cut}
namespace Line
variable (w : H.Line d M xs q N W)
include w
theorem window (h : H.Placed d y) (hm : H.Ready M) (hl : q.Legal)
    (t : Nat) (ht : t+5 ≤ W.length) (ht' : 1 ≤ t) :
    ∃ j, 2*t ≤ j ∧ j ≤ 2*t+8 ∧ H.goodGate d M q W j = true := by
  obtain ⟨L,U,R,hw,hL,hU,hR⟩ := window_four W t ht
  have hs := w.within
  have hf := w.follows
  rw [hw] at hs hf
  have hu := (split_sub (split_sub hs).1).2.1
  obtain ⟨P,hp,hb⟩ := no_four hU hu (follows_right (follows_left hf))
  obtain ⟨A,B,he⟩ := List.append_of_mem hp
  have h1 : A.length ≤ 3 := by rw [he,List.length_append,List.length_cons] at hU; omega
  have h2 : W = (L++A) ++ P::(B++R) := by simp [hw,he]
  have h3 : L++A ≠ [] := by
    intro h0; have := congrArg List.length h0; simp only [List.length_append,List.length_nil] at this
    omega
  have h4 : B++R ≠ [] := by simp; intro; exact List.ne_nil_of_length_pos hR
  have hx := w.gate h hm hl h2 h3 h4 hb
  obtain ⟨i,hlo,hhi,hg⟩ := narrow_gate h2 hx
  rw [List.length_append] at hlo hhi
  have hn := w.size
  exact ⟨i,by omega,by omega,gate_iff.mpr ⟨by omega,by omega,of_decide_eq_true hg⟩⟩

theorem gaps (h : H.Placed d y) (hm : H.Ready M) (hl : q.Legal) :
    DenseGaps W.flatten.length (H.goodGate d M q W) := by
  constructor
  · intro i hi
    obtain ⟨ha,hb,_⟩ := gate_iff.mp hi
    exact ⟨ha,hb⟩
  · intro i hi hh
    have hn := w.size
    obtain ⟨j,ha,hb,hj⟩ := w.window h hm hl ((i+1)/2) (by omega) (by omega)
    exact ⟨j,by omega,by omega,hj⟩
end Line
end ConstrainedForest.Instance.TrailSystem
