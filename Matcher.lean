import MarkBudget
/-! The only matching black box is Edmonds' general matching
polytope theorem with the cardinality objective. It has no hierarchy,
cut-degree or budget hypotheses. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α β : Type}

structure Subfamily (xs ys : List α) : Prop where
  unique : ys.Nodup
  incl : InSet xs ys
namespace Subfamily
variable {xs ys zs : List α}
theorem size (h : Subfamily xs ys) : ys.length ≤ xs.length := length_included h.unique h.incl
theorem trans (h : Subfamily xs ys) (g : Subfamily ys zs) : Subfamily xs zs :=
  ⟨g.unique,fun i hi => h.incl _ (g.incl i hi)⟩
theorem filtered (hd : xs.Nodup) (p : α → Bool) : Subfamily xs (xs.filter p) :=
  ⟨hd.sublist List.filter_sublist,fun _ hi => (List.mem_filter.mp hi).1⟩
end Subfamily

abbrev Matcher (α β : Type) := List α → List β → (α → β → Bool) → List α
namespace Matching
variable (xs : List α) (V : List β) (hit : α → β → Bool)
def ends (e : α) := rs V (fun v => ind (hit e v))
def incidences (r : α → Rat) (v : β) := rs xs (fun i => r i * ind (hit i v))
def inside (r : α → Rat) (S : List β) :=
  rs xs (fun i => r i * ind (decide (ends S hit i = 2)))

structure Integral (m : List α) : Prop where
  distinct : m.Nodup
  edges : InSet xs m
  degree : ∀ v ∈ V, rs m (fun e => ind (hit e v)) ≤ 1

structure Feasible (r : α → Rat) (t : Rat) : Prop where
  pos : 0 < t
  nonneg : Nonnegative xs r
  degree : ∀ v ∈ V, incidences xs hit r v ≤ t
  odd : ∀ S, Subfamily V S → 3 ≤ S.length → S.length%2=1 →
    2*inside xs hit r S ≤ ((S.length:Rat)-1)*t

/-- Edmonds 1965, Theorem (P), applied to the cardinality objective
with coordinates r/t. Edges are occurrences identified by their incidences.
Parallel occurrences can be pooled in this objective since at most one
of them can be chosen. A maximum matching can be returned by the
general graph matching algorithm, independently of r and t. -/
def Edmonds (solve : Matcher α β) := ∀ (es : List α) (vs : List β) (f : α → β → Bool),
  vs.Nodup → (∀ e ∈ es, ends vs f e = 2) →
  let m := solve es vs f
  Integral es vs f m ∧ ∀ r t, Feasible es vs f r t → rs es r ≤ (m.length:Rat)*t

theorem count_incident (r : α → Rat) :
    rs V (incidences xs hit r) = rs xs (fun e => r e * ends V hit e) := by
  unfold incidences ends
  rw [rs_swap V xs (fun v e => r e * ind (hit e v))]
  exact rs_congr fun _ _ => rs_smul _ _ _
end Matching
end ConstrainedForest
