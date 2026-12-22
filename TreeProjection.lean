import BundleSupport
/-! Transport a spanning-tree distribution through a projection
preserving endpoints up to reversal and initial contraction. -/
set_option autoImplicit false
namespace ConstrainedForest.Ends
open Planar Kruskal Strata Bundle
variable {α β : Type} {n : Nat} (E : Ends n α) (F : Ends n β) (p : α → β)
    (P : Mask n) (B : Group n) (xs : List α)

structure Projection : Prop where
  original : E.supported P xs
  image : ∀ i ∈ xs, P (F.left (p i)) = true ∧ P (F.right (p i)) = true
  crossing : ∀ D, B.refines D → ∀ i ∈ xs, F.openEdge D (p i) = E.openEdge D i

variable {E F p P B xs} {D : Group n} {t : List α} {r : α → Rat} {a s : Rat}
namespace Projection
variable (h : E.Projection F p P B xs)
include h

theorem tree_iff (ht : InSet xs t) : E.tree P B t ↔ F.tree P B (t.map p) := by
  simp only [tree,List.length_map]
  constructor
  · rintro ⟨_,hc,hn⟩
    refine ⟨?_,?_,hn⟩
    · intro b hb
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
      exact h.image _ (ht _ hi)
    · intro D hd hu
      obtain ⟨i,hi,he⟩ := hc D hd hu
      exact ⟨_,List.mem_map.mpr ⟨_,hi,rfl⟩,(h.crossing D hd i (ht _ hi)).trans he⟩
  · rintro ⟨_,hc,hn⟩
    refine ⟨fun i hi => h.original _ (ht i hi),?_,hn⟩
    intro D hd hu
    obtain ⟨b,hb,he⟩ := hc D hd hu
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    exact ⟨_,hi,(h.crossing D hd i (ht _ hi)).symm.trans he⟩

variable [DecidableEq β] {m : Law (List β)} {M : Decomposer β}

theorem supported_keys : F.supported P (keys p xs) := by
  intro b hb
  obtain ⟨i,hi,rfl⟩ := (key_iff _ _).mp hb
  exact h.image _ hi

theorem between_eq (hd : B.refines D) (r : α → Rat) :
    F.between D (keys p xs) (weight p xs r) = E.between D xs r := by
  rw [between,between,sum_weight]
  exact rs_congr fun i hi => congrArg (fun b => r i*ind b) (h.crossing _ hd _ hi)

theorem cover (hc : E.Cover P B xs (fun i => s*r i) a) :
    F.Cover P B (keys p xs) (fun b => s*weight p xs r b) a := by
  intro D hd hn
  rw [between_mul,h.between_eq hd,← between_mul]
  exact hc D hd hn

theorem packed (hm : ConvexRecovery M) (hp : Live P) (hr : Nonnegative xs r) (hs : 0 ≤ s)
    (hc : E.Cover P B xs (fun i => s*r i) 0) :
    let w := fun b => s*weight p xs r b
    F.Packed P B (keys p xs) w (F.distribution B (keys p xs) w M) :=
  decompose hm h.supported_keys hp (fun b _ => Rat.mul_nonneg hs (nonneg p hr b)) (h.cover hc)

theorem lift_trees (ht : m.Supports (F.candidate P B (keys p xs)))
    (hr : Restorable p xs r m) (z : α) :
    (restore z p xs r m).Supports (E.candidate P B xs) := by
  intro i hi
  obtain ⟨⟨j,hj,he⟩,hs,_⟩ := hr.records hi
  obtain ⟨hd,_,hc⟩ := ht j hj
  rw [← he] at hd hc
  exact ⟨nodup_of_projection hd,hs,(h.tree_iff hs).mpr hc⟩

theorem lift_packing (hp : F.Packed P B (keys p xs) (fun b => s*weight p xs r b) m)
    (hn : Nonnegative xs r) (z : α) :
    let l := restore z p xs r m
    l.Valid ∧ l.Supports (E.candidate P B xs) ∧ Capacity xs (fun i => s*r i) l ∧
    l.length ≤ m.length*(xs.length+1) := by
  have hr := restorable hp.loads hp.valid hn
  exact ⟨hr.correct z,h.lift_trees hp.trees hr z,hr.capacity z hp.loads,
    restore_size p xs r z fun i hi => ⟨(hp.trees i hi).1,(hp.trees i hi).2.1⟩⟩
end Projection
end ConstrainedForest.Ends
