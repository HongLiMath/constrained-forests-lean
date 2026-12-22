import LeafPruning
/-! Contract any partition, preserving the simple undirected adjacency
relation. No canonical ordering on the original vertices is required. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] (C : List (List α)) (G : Graph α)
def touches (A B : List α) := A.any (fun a => B.any (fun b => decide (Adj G a b)))
def contract := generate C (fun A B => decide (A ≠ B) && touches G A B)

variable {C G} {V A B : List α} {a b : α}
theorem touches_iff : touches G A B = true ↔ ∃ a ∈ A, ∃ b ∈ B, Adj G a b := by
  simp [touches]

theorem touches_symm : touches G A B = true → touches G B A = true := by
  rw [touches_iff,touches_iff]
  rintro ⟨a,ha,b,hb,h⟩
  exact ⟨b,hb,a,ha,h.symm⟩

theorem contract_adj : Adj (contract C G) A B ↔
    A ∈ C ∧ B ∈ C ∧ A ≠ B ∧ touches G A B = true := by
  simp only [contract,adjacent_generated,Bool.and_eq_true,decide_eq_true_iff]
  exact ⟨fun ⟨ha,hb,he⟩ => ⟨ha,hb,he.elim id (fun k => ⟨Ne.symm k.1,touches_symm k.2⟩)⟩,
    fun ⟨ha,hb,he⟩ => ⟨ha,hb,.inl he⟩⟩

theorem contract_supported (C : List (List α)) (G : Graph α) :
    Supported C (contract C G) := generate_support _ _

theorem contract_joins (h : Grouping V C) (hj : Joins V G) : Joins C (contract C G) := by
  intro X hx
  let Y : BSet α := fun a => C.any fun A => decide (a ∈ A) && X A
  have hy : ∀ A ∈ C, ∀ a ∈ A, Y a = X A := by
    intro A ha a ha'
    apply Bool.eq_iff_iff.mpr
    simp only [Y,List.any_eq_true,Bool.and_eq_true,decide_eq_true_iff]
    constructor
    · rintro ⟨B,hb,hb',hx'⟩
      rw [h.separate A ha B hb a ha' hb',hx']
    · exact fun k => ⟨A,ha,ha',k⟩
  have hs : Coherent V G Y := by
    intro a ha b hb he
    obtain ⟨A,hA,ha'⟩ := h.cover _ ha
    obtain ⟨B,hB,hb'⟩ := h.cover _ hb
    rw [hy A hA a ha',hy B hB b hb']
    by_cases hh : A = B
    · rw [hh]
    exact hx A hA B hB (contract_adj.mpr ⟨hA,hB,hh,touches_iff.mpr ⟨a,ha',b,hb',he⟩⟩)
  intro A hA B hB
  obtain ⟨a,ha⟩ := h.nonempty _ hA
  obtain ⟨b,hb⟩ := h.nonempty _ hB
  rw [← hy A hA a ha,← hy B hB b hb]
  exact hj Y hs a ((h.within _ hA).incl _ ha) b ((h.within _ hB).incl _ hb)
end ConstrainedForest.FG
