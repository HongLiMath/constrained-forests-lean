import TwoUsable
/-! Compute usable edges whose endpoints can also each be prescribed as a leaf. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V U W C R : List α} {G T : Graph α}
    {a b c d e w x y z : α} {k : Nat}

def safeTest (V : List α) (G : Graph α) (a b : α) :=
  decide (a ≠ b) && decide (Adj G a b) &&
    linked (exceptPair V a b) (induced (exceptPair V a b) G) &&
    linked (without V a) (induced (without V a) G) &&
    linked (without V b) (induced (without V b) G)

def safeEdges (V : List α) (G : Graph α) := generate V (safeTest V G)

structure SafeEdge (V : List α) (G : Graph α) (a b : α) : Prop extends Usable V G a b where
  dropLeft : Joins (without V a) G
  dropRight : Joins (without V b) G

theorem SafeEdge.symm (h : SafeEdge V G a b) : SafeEdge V G b a :=
  ⟨h.toUsable.symm,h.dropRight,h.dropLeft⟩
theorem safe_test (hd : V.Nodup) (ha : a ∈ V) (hb : b ∈ V) :
    safeTest V G a b = true ↔ SafeEdge V G a b := by
  have hp : (exceptPair V a b).Nodup := (remove_sub hd _).unique
  simp only [safeTest,Bool.and_eq_true,decide_eq_true_iff,join_test hp,
    join_test (without_sub hd a).unique,join_test (without_sub hd b).unique]
  exact ⟨fun ⟨⟨⟨⟨hne,he⟩,hj⟩,hl⟩,hr⟩ => ⟨⟨ha,hb,hne,he,hj⟩,hl,hr⟩,
    fun h => ⟨⟨⟨⟨h.ne,h.edge⟩,h.joined⟩,h.dropLeft⟩,h.dropRight⟩⟩

theorem safe_iff (hd : V.Nodup) : Adj (safeEdges V G) a b ↔ SafeEdge V G a b := by
  rw [safeEdges,adjacent_generated]
  constructor
  · rintro ⟨ha,hb,he|he⟩
    · exact (safe_test hd ha hb).mp he
    · exact ((safe_test hd hb ha).mp he).symm
  · exact fun he => ⟨he.left,he.right,.inl ((safe_test hd he.left he.right).mpr he)⟩

theorem Intact.safe (h : Intact V G) (he : Usable V G a b) : Adj (safeEdges V G) a b :=
  (safe_iff h.unique).mpr ⟨he,h.delete _ he.left,h.delete _ he.right⟩

def Evades (V : List α) (G : Graph α) (k : Nat) :=
  ∀ U, Subfamily V U → U.length ≤ k →
    ∃ a ∈ V, ∃ b ∈ V, Adj G a b ∧ a ∉ U ∧ b ∉ U

theorem Intact.evades_one (h : Intact V G) (hm : 3 ≤ V.length) :
    Evades V (safeEdges V G) 1 := by
  intro U _ hu
  obtain ⟨w,hw,hn⟩ := fresh_from (U:=U) h.unique (by omega)
  obtain ⟨a,b,ha,hb,hne⟩ := h.two_neighbors hm hw
  by_cases he : a ∈ U
  · refine ⟨w,hw,b,hb.right,h.safe hb,hn,fun hx => ?_⟩
    have hh : InSet U [a,b] := by simp [InSet]; grind
    have := length_included (by simp [hne] : [a,b].Nodup) hh
    simp at this; omega
  · exact ⟨w,hw,a,ha.right,h.safe ha,hn,he⟩
end ConstrainedForest.FG
