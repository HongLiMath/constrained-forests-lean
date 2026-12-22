import AvoidTwo
/-! Usable pairs and vertex deletion. We only need induced connectivity and cut labels. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V U W C R : List α} {G T : Graph α}
    {a b c d e w x y z : α} {k : Nat}

def exceptPair (V : List α) (a b : α) := removePath V [a,b]
@[simp] theorem in_exceptPair : c ∈ exceptPair V a b ↔ c ∈ V ∧ c ≠ a ∧ c ≠ b := by
  simp [exceptPair]
theorem without_sub (hd : V.Nodup) (a : α) : Subfamily V (without V a) := Subfamily.filtered hd _

structure Intact (V : List α) (G : Graph α) : Prop where
  unique : V.Nodup
  joins : Joins V G
  delete : ∀ a ∈ V, Joins (without V a) G

structure Usable (V : List α) (G : Graph α) (a b : α) : Prop where
  left : a ∈ V
  right : b ∈ V
  ne : a ≠ b
  edge : Adj G a b
  joined : Joins (exceptPair V a b) G

omit [DecidableEq α] in
theorem Joins.same_nodes (h : Joins V G) (hv : InSet V U) (hu : InSet U V) : Joins U G :=
  fun X hx a ha b hb => h X (hx.restrict hu) a (hv _ ha) b (hv _ hb)

theorem Usable.symm (h : Usable V G a b) : Usable V G b a := by
  refine ⟨h.right,h.left,Ne.symm h.ne,h.edge.symm,h.joined.same_nodes ?_ ?_⟩ <;>
    intro x hx <;> simp only [in_exceptPair] at hx ⊢ <;> exact ⟨hx.1,hx.2.2,hx.2.1⟩

theorem Joins.cross_to (h : Joins V G) (ha : a ∈ V) (hb : b ∈ V) (hu : a ∈ U)
    (hv : b ∉ U) : ∃ x ∈ V, ∃ y ∈ V, x ∈ U ∧ y ∉ U ∧ Adj G x y := by
  by_cases he : ∃ x ∈ V, ∃ y ∈ V, x ∈ U ∧ y ∉ U ∧ Adj G x y
  · exact he
  have hc : Coherent V G (fun x => decide (x ∈ U)) := by
    intro x hx y hy hxy
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff]
    exact ⟨fun h1 => Classical.byContradiction fun h2 => he ⟨_,hx,_,hy,h1,h2,hxy⟩,
      fun h2 => Classical.byContradiction fun h1 => he ⟨_,hy,_,hx,h2,h1,hxy.symm⟩⟩
  have := h _ hc _ ha _ hb
  simp [hu,hv] at this
end ConstrainedForest.FG
