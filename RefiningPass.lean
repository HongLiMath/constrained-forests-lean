import RebuildCorrect
/-! One simultaneous pass, with exact source membership, cost preservation and insertion bound. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

structure Refining (u : Table n) (P : Mask n) (L : Book n) (F : Branch n → Book n) : Prop where
  before : History u P L
  atNode : ∀ q ∈ L, Refinement q (F q)

namespace Refining
variable {F : Branch n → Book n} {G : Near.Graph n} {z : Rat} (s : Refining u P L F)
include s
theorem after : History u P (splice P L F) := (History.spliced s.before s.atNode).1
theorem sum (f : Branch n → Rat) :
    rs (splice P L F) f = rs L (fun q => rs (F q) f) := (History.spliced s.before s.atNode).2 f
theorem source : r ∈ splice P L F ↔ ∃ q ∈ L, r ∈ F q := by
  rw [← List.mem_flatMap]
  have he : ∀ f : Branch n → Rat, rs (splice P L F) f = rs (L.flatMap F) f :=
    fun f => (s.sum f).trans (rs_flat _ _ _).symm
  exact ⟨transfer_mem he,transfer_mem (fun f => (he f).symm)⟩

theorem base_eq : base (splice P L F) = base L := by
  rw [base,s.sum]
  exact rs_congr fun q hq => (s.atNode q hq).fixed (s.before.member _ hq).2.1

theorem extra (hz : 0 ≤ z) (he : ∀ q ∈ L, ∀ r ∈ F q, r.top ≠ q.top → excess G r.top ≤ z) :
    rs (splice P L F) (cost G) ≤ rs L (cost G)+2*z*rs L Branch.weight := by
  rw [s.sum,← rs_smul,← rs_add]
  apply rs_mono
  intro q hq
  obtain ⟨_,hl,hp⟩ := s.before.member _ hq
  exact (s.atNode _ hq).cost_bound hl (Rat.le_of_lt hp.pos) hz (he _ hq)

theorem attached (hq : q ∈ L) : ∃ r ∈ splice P L F, r.top=q.top ∧ r.p=q.p := by
  obtain ⟨r,R,he,ht,hp⟩ := (s.atNode _ hq).top (s.before.member _ hq).2.1
  exact ⟨r,s.source.mpr ⟨q,hq,by rw [he]; exact List.mem_cons_self⟩,ht,hp⟩
end Refining
end ConstrainedForest.Strata
