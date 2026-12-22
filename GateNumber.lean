import NestedPrefix
/-! Represent a possible interface by its number of left children.
For an odd number try both members of the boundary pair. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)

def pickGate (W : Strand I) (U P : Position I) :=
  (P.find? (fun a => H.lowGap d M q W (U++[a]))).getD (P.headD q.top)
def beforeGate (W : Strand I) := pairedTake (H.pickGate d M q W) W
def goodGate (W : Strand I) (i : Nat) :=
  decide (2 ≤ i) && decide (i+2 ≤ W.flatten.length) &&
    H.lowGap d M q W (H.beforeGate d M q W i)
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}
variable {W L R : Strand I} {U V : Position I} {B : I.Cut}

theorem gate_iff {i : Nat} : H.goodGate d M q W i = true ↔
    2 ≤ i ∧ i+2 ≤ W.flatten.length ∧
    H.gapFee d M q W (H.beforeGate d M q W i) ≤ 1+ν := by
  simp [goodGate,lowGap,and_assoc]
theorem pickGate_mem (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (q : Branch I.n)
    (W : Strand I) (U : Position I) (hp : P.length = 2) : H.pickGate d M q W U P ∈ P := by
  unfold pickGate
  cases he : P.find? _ with
  | some a => exact List.mem_of_find?_eq_some he
  | none =>
    obtain ⟨a,b,rfl⟩ := length_pair hp
    exact List.mem_cons_self

theorem whole_gate (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (q : Branch I.n)
    (hw : W=L++R) :
    H.beforeGate d M q W (2*L.length) = L.flatten := by
  rw [beforeGate,paired_even,hw,take_left]

theorem narrow_gate (hw : W=L++P::R) (hx : H.NarrowAt d M q W L P) :
    ∃ i, 2*L.length ≤ i ∧ i ≤ 2*L.length+2 ∧
      H.lowGap d M q W (H.beforeGate d M q W i) = true := by
  rcases hx with ht|ht|ht
  · exact ⟨_,Nat.le_refl _,Nat.le_add_right _ 2,by rwa [H.whole_gate d M q hw]⟩
  · have he := search_spec (P.headD q.top) (p:=fun a => H.lowGap d M q W (L.flatten++[a])) ht
    refine ⟨2*L.length+1,by omega,by omega,?_⟩
    have hs : H.beforeGate d M q W (2*L.length+1) = L.flatten++[H.pickGate d M q W L.flatten P] := by
      rw [beforeGate,hw,paired_odd]
    rw [hs]; exact he.2
  · have hh : W=(L++[P])++R := by simp [hw]
    refine ⟨2*(L++[P]).length,by simp; omega,by simp; omega,?_⟩
    rw [H.whole_gate d M q hh,List.flatten_append]
    simpa using ht
namespace Line
variable (w : H.Line d M xs q N W)
include w

theorem paired : PairsOf W (H.pickGate d M q W) :=
  ⟨w.flat.unique,fun _ hp => w.pair hp,fun _ hp _ => H.pickGate_mem d M q _ _ (w.pair hp)⟩
theorem gate_order : PrefixOrder W.flatten (H.beforeGate d M q W) := w.paired.order
theorem size : W.flatten.length = 2*W.length := w.paired.size
end Line
end ConstrainedForest.Instance.TrailSystem
