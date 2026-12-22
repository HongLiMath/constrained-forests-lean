import CrossingRank
/-! Kruskal selection of labelled edges on a contracted vertex set.
The witness is an ordered list of the actual labels chosen. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Kruskal Planar BSet
variable {n : Nat} {P : Mask n} {α : Type} {B D R : Group n}

theorem Blocks.finer (B : Group n) : B.refines B := fun _ => sub_refl _
theorem Blocks.finer_trans (h : B.refines D) (k : D.refines R) : B.refines R :=
  fun _ => sub_trans (h _) (k _)

theorem Blocks.join_refines {a b : Fin n} (h : B.refines D) (he : D.cell a b = true) :
    (B.join a b).refines D := by
  apply (B.join a b).stable_refines.mpr
  intro X hx
  exact (B.stable_join _ _ _).mpr ⟨B.mono h hx,hx a b he⟩
theorem one_after (h : One P B) (k : B.refines D) : One P D :=
  fun x y hx hy => k x y (h x y hx hy)

namespace Ends
variable (E : Ends n α) (xs : List α) (w : α → Rat)

def pick (B : Group n) := argmin w (xs.filter (E.openEdge B))
def grow : Nat → Group n → List α
  | 0,_ => []
  | k+1,B =>
    match E.pick xs w B with
    | none => []
    | some e => e::grow k (E.merge B e).cache
def greedy (B : Group n) := E.grow xs w n B

structure Lightest (B : Group n) (e : α) : Prop where
  mem : e ∈ xs
  fresh : E.openEdge B e = true
  min : ∀ i ∈ xs, E.openEdge B i = true → w e ≤ w i

inductive Scan (P : Mask n) : Group n → List α → Prop
  | stop {B} (h : One P B) : Scan P B []
  | take {B e es} (h : E.Lightest xs w B e) (tail : Scan P (E.merge B e) es) :
      Scan P B (e::es)

variable {E xs w} {e : α} {es ys : List α}
theorem fresh_iff : E.openEdge B e = true ↔ B.cell (E.left e) (E.right e) = false := by
  simp [openEdge]
theorem new_edge : E.openEdge (E.merge B e) e = false := by
  simp [merge,openEdge,B.joined]
theorem persist (h : B.refines D) (he : E.openEdge D e = true) :
    E.openEdge B e = true := fresh_iff.mpr <| Bool.eq_false_iff.mpr fun hv =>
    Bool.noConfusion ((fresh_iff.mp he).symm.trans (h _ _ hv))
theorem pick_spec (h : E.pick xs w B = some e) : E.Lightest xs w B e := by
  obtain ⟨he,hl⟩ := argmin_spec h
  obtain ⟨hm,hn⟩ := List.mem_filter.mp he
  exact ⟨hm,hn,fun _ hi hw => hl _ (List.mem_filter.mpr ⟨hi,hw⟩)⟩

theorem connects.coarser (h : E.connects P B xs) (hd : B.refines D) : E.connects P D xs :=
  fun R hr => h R (Blocks.finer_trans hd hr)
theorem connects.add (h : E.connects P B xs) (hs : ∀ i ∈ xs, i ∈ ys) :
    E.connects P B ys := by
  intro D hd he
  obtain ⟨i,hi,hf⟩ := h D hd he
  exact ⟨i,hs _ hi,hf⟩
theorem connects.pick_end (h : E.connects P B xs) (hp : E.pick xs w B = none) : One P B := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨i,hi,hf⟩ := h B B.finer hn
  have hm := List.mem_filter.mpr ⟨hi,hf⟩
  rw [argmin_empty.mp hp] at hm; contradiction
theorem connects.prepend (h : E.connects P (E.merge B e) es) :
    E.connects P B (e::es) := by
  intro D hd hn
  cases he : D.cell (E.left e) (E.right e) with
  | false => exact ⟨e,List.mem_cons_self,fresh_iff.mpr he⟩
  | true =>
    obtain ⟨i,hi,hf⟩ := h D (Blocks.join_refines hd he) hn
    exact ⟨i,List.mem_cons_of_mem _ hi,hf⟩

theorem grow_spec (hs : E.supported P xs) (hc : E.connects P B xs) (w : α → Rat)
    {k : Nat} (hk : card (B.onto P) ≤ k) : E.Scan xs w P B (E.grow xs w k B) := by
  induction k generalizing B with
  | zero =>
    apply Scan.stop
    intro x y hx _
    have hm := mass_positive (B.onto_iff.mpr ⟨x,hx,rfl⟩)
    rw [mass_card,Nat.eq_zero_of_le_zero hk] at hm
    exact False.elim ((by decide +kernel : ¬ (1:Rat) ≤ ((0:Nat):Rat)) hm)
  | succ k ih =>
    rw [grow]
    split
    next h => exact .stop (hc.pick_end h)
    next i h =>
      have hh := pick_spec h
      obtain ⟨hl,hr⟩ := hs _ hh.mem
      have hh' := B.card_join hl hr (fresh_iff.mp hh.fresh)
      rw [Blocks.cache_eq]
      apply Scan.take hh
      exact ih (hc.coarser (B.refines_join _ _)) (by unfold merge; omega)

theorem greedy_spec (hs : E.supported P xs) (hc : E.connects P B xs) (w : α → Rat) :
    E.Scan xs w P B (E.greedy xs w B) := grow_spec hs hc w (card_le_n _)

namespace Scan
variable (h : E.Scan xs w P B es)
include h
theorem mem : ∀ i ∈ es, i ∈ xs ∧ E.openEdge B i = true := by
  induction h with
  | stop => simp
  | @take B e es hh _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨hh.mem,hh.fresh⟩
    obtain ⟨hm,hf⟩ := ih _ hi
    exact ⟨hm,persist (B.refines_join _ _) hf⟩
theorem unique : es.Nodup := by
  induction h with
  | stop => simp
  | @take B e es _ ht ih =>
    exact List.nodup_cons.mpr ⟨fun he => Bool.noConfusion
      ((ht.mem e he).2.symm.trans new_edge),ih⟩

theorem spans : E.connects P B es := by
  induction h with
  | stop hc => exact fun _ hr hn => False.elim (hn (one_after hc hr))
  | take _ _ ih => exact ih.prepend
theorem length (hs : E.supported P xs) (hl : Live P) :
    (es.length:Rat)+1 = B.rank P := by
  induction h with
  | @stop B hc =>
    obtain ⟨a,ha⟩ := hl
    rw [B.rank_one ha (fun _ hu => hc _ _ ha hu)]
    simp
  | @take B e es hh _ ih =>
    obtain ⟨ha,hb⟩ := hs _ hh.mem
    rw [B.rank_join ha hb (fresh_iff.mp hh.fresh),List.length_cons,
      Rat.natCast_add,Rat.natCast_ofNat,ih]
    rfl
theorem is_tree (hs : E.supported P xs) (hl : Live P) : E.tree P B es :=
  ⟨fun i hi => hs _ (h.mem i hi).1,h.spans,h.length hs hl⟩
end Scan
end Ends
end ConstrainedForest
