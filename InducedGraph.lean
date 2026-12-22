import ColorClass
/-! Connectivity on an induced subgraph, stated without relabelling
its vertex list. Boolean labels are enough to certify every cut. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (p : α → α → Bool)
def Coherent (X : BSet α) := ∀ a ∈ V, ∀ b ∈ V, Adj G a b → X a = X b
def Joins := ∀ X, Coherent V G X → Constant V X
def generate := V.flatMap fun a => (V.filter (p a)).map (fun b => (a,b))

variable {V G p} {T : Graph α} {X : BSet α} {a b : α}
theorem generated : (a,b) ∈ generate V p ↔ a ∈ V ∧ b ∈ V ∧ p a b = true := by
  simp [generate,and_assoc]; grind
theorem adjacent_generated : Adj (generate V p) a b ↔
    a ∈ V ∧ b ∈ V ∧ (p a b = true ∨ p b a = true) := by
  rw [Adj,generated,generated]; grind
theorem generate_support (V : List α) (p : α → α → Bool) : Supported V (generate V p) := by
  rintro ⟨x,y⟩ he
  exact ⟨(generated.mp he).1,(generated.mp he).2.1⟩

theorem Stable.coherent (h : Stable G X) (V : List α) : Coherent V G X :=
  fun _ _ _ _ he => he.equal h
theorem Coherent.stable (h : Coherent V G X) (hs : Supported V T)
    (ht : ∀ e ∈ T, Adj G e.1 e.2) : Stable T X :=
  fun _ he => h _ (hs _ he).1 _ (hs _ he).2 (ht _ he)
theorem Coherent.restrict {W : List α} (h : Coherent V G X) (hw : InSet V W) :
    Coherent W G X := fun _ ha _ hb => h _ (hw _ ha) _ (hw _ hb)
theorem Joins.connected (h : Joins V G) : Connected V G :=
  fun _ hx => h _ (hx.coherent _)
theorem Connected.joins (h : Connected V G) (hs : Supported V G) : Joins V G :=
  fun _ hx => h _ (hx.stable hs (fun _ he => .inl he))
theorem Joins.add_edges (h : Joins V G) (ht : ∀ a ∈ V, ∀ b ∈ V, Adj G a b → Adj T a b) :
    Joins V T :=
  fun _ hx => h _ (fun _ ha _ hb he => hx _ ha _ hb (ht _ ha _ hb he))
theorem single_joins (a : α) (G : Graph α) : Joins [a] G := by
  intro X _ x hx y hy
  rw [List.mem_singleton.mp hx,List.mem_singleton.mp hy]
theorem Adj.joins (h : Adj G a b) : Joins [a,b] G := by
  intro X hx x hu y hv
  have ht := hx a (by simp) b (by simp) h
  simp at hu hv
  grind

variable [DecidableEq α]
def induced (V : List α) (G : Graph α) :=
  G.filter (fun e => decide (e.1 ∈ V) && decide (e.2 ∈ V))

theorem induced_adj : Adj (induced V G) a b ↔ a ∈ V ∧ b ∈ V ∧ Adj G a b := by
  simp only [Adj,induced,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
  grind
theorem induced_support (V : List α) (G : Graph α) : Supported V (induced V G) := by
  intro e he
  exact ⟨of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp he).2).1,
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp he).2).2⟩

theorem join_test (hd : V.Nodup) (G : Graph α) : linked V (induced V G) = true ↔ Joins V G := by
  rw [linked_iff hd (induced_support _ _)]
  exact ⟨fun h X hx => h _ (hx.stable (induced_support _ _)
    (fun _ he => .inl (List.mem_filter.mp he).1)),
    fun h X hx => h X (fun _ ha _ hb he => (induced_adj.mpr ⟨ha,hb,he⟩).equal hx)⟩
end ConstrainedForest.FG
