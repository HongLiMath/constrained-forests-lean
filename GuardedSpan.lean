import PrefixInterval
/-! The two guarded ends ensure that every position meeting the
chosen interval has both tree neighbors on this same path. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)

def stretch (W : Strand I) := cutSpan (H.beforeGate d M q W)
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {W L R : Strand I} {U V : Position I} {B : I.Cut}

variable {i j : Nat}

theorem good_range (hi : H.goodGate d M q W i = true) :
    2 ≤ i ∧ i+2 ≤ W.flatten.length :=
  ⟨(gate_iff.mp hi).1,(gate_iff.mp hi).2.1⟩
namespace Line
variable (w : H.Line d M xs q N W)
include w

theorem stretch_sub (hj : H.goodGate d M q W j = true) (i : Nat) :
    Subfamily W.flatten (H.stretch d M q W i j) :=
  w.gate_order.portion_sub _ (Nat.le_trans (Nat.le_add_right j 2) (good_range hj).2)

theorem guards (hi : H.goodGate d M q W i = true) (hj : H.goodGate d M q W j = true)
    (ha : A ∈ H.stretch d M q W i j) (hw : W = L++P::R) (hp : A ∈ P) :
    L ≠ [] ∧ R ≠ [] := by
  obtain ⟨ha',hn⟩ := in_portion.mp ha
  have hl := good_range hi
  have hr := good_range hj
  have hlen := w.size
  constructor
  · rintro rfl
    have hw' : W=[P]++R := hw
    have ht : H.beforeGate d M q W 2 = P := by
      have hs := H.whole_gate d M q hw'
      simpa using hs
    exact hn (w.gate_order.nested 2 i hl.1 (by omega) _ (ht.symm ▸ hp))
  · rintro rfl
    have hm := H.whole_gate d M q hw
    have hl' : W.length = L.length + 1 := by simp [hw]
    have ht := w.gate_order.nested j (2*L.length) (by omega) (by omega) _ ha'
    rw [hm] at ht
    have hd := w.flat.unique
    rw [hw,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil] at hd
    exact (List.nodup_append.mp hd).2.2 _ ht _ hp rfl

theorem contained (hi : H.goodGate d M q W i = true) (hj : H.goodGate d M q W j = true)
    (ha : A ∈ H.stretch d M q W i j) (hg : Adj (H.cheapGraph d M q) A B) :
    B ∈ W.flatten := by
  obtain ⟨P,hp,hA⟩ := List.mem_flatten.mp ((w.stretch_sub hj i).incl _ ha)
  obtain ⟨Q,hq,hB⟩ := w.grouping.cover B (kid_adj.mp hg).2.1
  by_cases he : P = Q
  · exact List.mem_flatten.mpr ⟨Q,he ▸ hp,hB⟩
  obtain ⟨L,R,hw⟩ := List.append_of_mem hp
  obtain ⟨hl,hr⟩ := w.guards hi hj ha hw hA
  have ht := w.complete P hp Q hq he _ hA _ hB hg
  have hm : Q ∈ W := by
    rw [hw]
    rcases w.neighbors_inside hw hl hr ht with h1|h1
    · exact List.mem_append.mpr (.inl h1)
    · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ h1))
  exact List.mem_flatten.mpr ⟨Q,hm,hB⟩
end Line
end ConstrainedForest.Instance.TrailSystem
