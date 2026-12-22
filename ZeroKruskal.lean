import HierarchySlice
/-! Kruskal edges at price zero already join every zero ultrametric
class. In particular tied prices require no extra positivity assumption. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet
namespace Kruskal
variable {n : Nat} {P X : BSet (Fin n)} {d : Table n} {B : Group n} {qs : Log n}
    {a b : Fin n} {s : Rat}
theorem Chain.joined_by (h : Chain P d B qs) (hb : B.stable X)
    (hs : ∀ q ∈ qs, q.p ≤ s → X q.a = X q.b) :
    ∀ q ∈ qs, q.p ≤ s → q.next.stable X := by
  induction h with
  | stop => simp
  | @step q qs hl ht ih =>
    intro r hr hr'
    have hx : q.p ≤ s := Rat.le_trans ((Chain.step hl ht).lower hl.min r hr) hr'
    have hy := (q.B.stable_join q.a q.b X).mpr ⟨hb,hs q List.mem_cons_self hx⟩
    rcases List.mem_cons.mp hr with rfl|he
    · exact hy
    · exact ih hy (fun i hi => hs i (List.mem_cons_of_mem _ hi)) r he hr'

theorem bott_flat (ha : P a = true) (hb : P b = true) (hh : bott P d a b ≤ s)
    (hs : ∀ q ∈ run P d, q.p ≤ s → X q.a = X q.b) : X a = X b := by
  by_cases he : a=b
  · rw [he]
  have hn : (start n).cell a b = false := decide_eq_false he
  obtain ⟨q,hq,hf,_,hk⟩ := (run_spec P d).attains ha hb hn
  rw [bott_eq,hf] at hh
  exact (run_spec P d).joined_by (Blocks.identity_stable X) hs q hq hh a b hk
end Kruskal

namespace Instance.TrailSystem
open Kruskal
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {X : I.Cut}
theorem flat_coarse (H : I.TrailSystem) (d : Table I.n)
    (hs : ∀ q ∈ run H.P d, q.p ≤ 0 → X q.a = X q.b) :
    FlatTips (I:=I) (H.coarseBott d) H.P X := by
  intro a b ha hb hh
  apply bott_flat ha hb _ hs
  apply Rat.not_lt.mp
  intro h
  have hp := lt_le h (H.rounded_bound d h).1
  unfold coarseBott at hh
  rw [hh] at hp
  exact Rat.not_lt.mpr Rat.le_refl hp
end Instance.TrailSystem
end ConstrainedForest
