import FirstFinish
/-! A prescribed pendant set and its complement must both induce connected graphs. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V U W C R : List α} {G T : Graph α}
    {a b c d e w x y z : α} {k : Nat}

structure Pendant (V : List α) (G : Graph α) (U : List α) : Prop where
  unique : V.Nodup
  joined : Joins V G
  small : Subfamily V U
  live : 0 < U.length
  proper : U.length < V.length
  front : Joins U G
  back : Joins (removePath V U) G

theorem Pendant.single (hd : V.Nodup) (hj : Joins V G) (hm : 2 ≤ V.length) (ha : a ∈ V)
    (hh : Joins (without V a) G) : Pendant V G [a] :=
  ⟨hd,hj,⟨by simp,Cuts.one_in ha⟩,by simp,hm,single_joins _ _,
    by simpa [without,removePath] using hh⟩

theorem SafeEdge.pair (h : SafeEdge V G a b) (hd : V.Nodup) (hj : Joins V G)
    (hm : 3 ≤ V.length) : Pendant V G [a,b] :=
  ⟨hd,hj,⟨by simp [h.ne],Cuts.more_in h.left (Cuts.one_in h.right)⟩,by simp,
    hm,h.edge.joins,h.joined⟩

def crossList (V : List α) (G : Graph α) (U : List α) :=
  generate V (fun a b => decide (a ∈ U) && decide (b ∉ U) && decide (Adj G a b))

namespace Pendant
variable (h : Pendant V G U)
include h
theorem rest_pos : 0 < (removePath V U).length := by
  have := remove_length h.unique h.small
  have := h.proper
  omega

theorem edge : ∃ a ∈ U, ∃ b ∈ removePath V U, Adj G a b ∧ (crossList V G U).take 1=[(a,b)] := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil U (List.ne_nil_of_length_pos h.live)
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos h.rest_pos)
  obtain ⟨i,hi,j,hj,h1,h2,h3⟩ := h.joined.cross_to (h.small.incl _ hx) (mem_removePath.mp hy).1
    hx (mem_removePath.mp hy).2
  have hi' : (i,j) ∈ crossList V G U := by
    rw [crossList,generated]
    simp [hi,hj,h1,h2,h3]
  cases he : crossList V G U with
  | nil => rw [he] at hi'; contradiction
  | cons e T =>
    have hh : (e.1,e.2) ∈ crossList V G U := by rw [he]; exact List.mem_cons_self
    simp only [crossList,generated,Bool.and_eq_true,decide_eq_true_iff] at hh
    exact ⟨e.1,hh.2.2.1.1,e.2,mem_removePath.mpr ⟨hh.2.1,hh.2.2.1.2⟩,hh.2.2.2,rfl⟩
end Pendant
end ConstrainedForest.FG
