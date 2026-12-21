import Degree
import Quotient
/-! The quotient is indexed by a representative of each component.
Unused names have empty fibers. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet
namespace Blocks
variable {n : Nat} (B : Blocks (Fin n))

def fiber (v : Fin n) : BSet (Fin n) := fun x => Proper.singleton v (B.rep x)
theorem fiber_eq (v : Fin n) : B.fiber (B.rep v) = B.cell v := by
  exact (B.image_cell (B.selected_rep v)).trans (B.congr v (B.rep v) (B.rep_mem v)).symm

theorem fiber_mem {u v : Fin n} : B.fiber v u = true ↔ B.rep u = v := by
  simp [fiber,Proper.singleton]

theorem fiber_stable (v : Fin n) : B.stable (B.fiber v) := by
  intro x y h
  unfold fiber
  rw [B.rep_eq.mpr h]

theorem rep_coarser {D : Blocks (Fin n)} (h : B.refines D) (v : Fin n) :
    D.rep (B.rep v) = D.rep v :=
  D.rep_eq.mpr (h _ _ (B.symm (B.rep_mem v)))

def onto (X : BSet (Fin n)) : BSet (Fin n) :=
  fun v => (List.finRange n).any (fun w => X w && decide (B.rep w = v))

theorem onto_iff {X : BSet (Fin n)} {v : Fin n} :
    B.onto X v = true ↔ ∃ w, X w = true ∧ B.rep w = v := by
  simp [onto,List.any_eq_true,mem_all]

theorem image_bound (X : BSet (Fin n)) : mass (B.onto X) ≤ mass X := by
  unfold mass
  conv => rhs; rw [← count_fibers B.rep]
  apply rs_mono_fin
  intro v
  let g := fun x => if B.rep x = v then ind (X x) else 0
  have h0 : ∀ x ∈ List.finRange n, 0 ≤ g x := by
    intro x _
    unfold g
    split
    · exact ind_nonneg _
    · exact Rat.le_refl
  cases he : B.onto X v with
  | false => exact rs_nonneg h0
  | true =>
    obtain ⟨x,hx,hrep⟩ := B.onto_iff.mp he
    have h := rs_ge h0 (mem_all x)
    have hz : g x = 1 := by simp [g,hx,hrep]
    rw [hz] at h
    exact h
end Blocks

namespace Instance
variable (I : Instance)
abbrev Partition := Blocks (Fin I.n)

def compressed (B : I.Partition) := I.quotient B.rep I.price I.nonneg

def act (B : I.Partition) : I.Cut := fun v => I.f (B.fiber v)
def activeAt (B : I.Partition) : I.Cut := fun u => I.f (B.cell u)
def count (B : I.Partition) := mass (I.act B)
def rate (B : I.Partition) (e : Fin I.m) :=
  rs (List.finRange I.n) (fun v => ind (I.act B v)*ind (I.cutBit (B.fiber v) e))

theorem compressed_terminal (B : I.Partition) (v : Fin I.n) :
    Proper.terminal (I.compressed B).f v = I.act B v := rfl

theorem act_rep (B : I.Partition) (u : Fin I.n) :
    I.act B (B.rep u) = I.activeAt B u := by unfold act activeAt; rw [B.fiber_eq]

theorem selected_active {B : I.Partition} {v : Fin I.n} (h : I.act B v = true) :
    B.selected v = true := by
  cases hs : B.selected v with
  | true => rfl
  | false =>
    change I.f (fun u => Proper.singleton v (B.rep u)) = true at h
    rw [B.image_nil hs,I.proper.empty] at h
    contradiction

theorem active_predecessor {B D : I.Partition} (h : B.refines D)
    {v : Fin I.n} (hv : I.act D v = true) :
    ∃ u, I.act B u = true ∧ D.rep u = v := by
  obtain ⟨x,hx,hactive⟩ := Blocks.nonzero_class B I.proper
    (B.mono h (D.fiber_stable v)) hv
  exact ⟨B.rep x, (I.act_rep B x).trans hactive,
    (B.rep_coarser h x).trans (D.fiber_mem.mp hx)⟩

theorem count_decreases {B D : I.Partition} (h : B.refines D) :
    I.count D ≤ I.count B := by
  apply Rat.le_trans _ (D.image_bound (I.act B))
  exact mass_mono fun _ hv => D.onto_iff.mpr (I.active_predecessor h hv)

theorem count_le_terminals (B : I.Partition) : I.count B ≤ (I.terminals:Rat) := by
  rw [I.count_terminals]
  apply Rat.le_trans _ (B.image_bound (Proper.terminal I.f))
  apply mass_mono
  intro v hv
  obtain ⟨w,hw,ht⟩ := I.proper.has_terminal hv
  exact B.onto_iff.mpr ⟨w,ht,B.fiber_mem.mp hw⟩

theorem two_active {B : I.Partition} {v : Fin I.n} (hv : I.act B v = true) :
    2 ≤ I.count B := by
  obtain ⟨w,hne,hw⟩ := (I.compressed B).proper.other_terminal (v:=v) hv
  have h := rs_two (a:=w) (b:=v) hne (f:=fun u => ind (I.act B u)) (fun _ => ind_nonneg _)
  dsimp only at h
  change I.act B w = true at hw
  rw [hv,hw,ind_true] at h
  exact Rat.le_trans (by decide +kernel : (2:Rat) ≤ 1+1) h

theorem act_if_unfinished {F : I.Edges} (h : ¬I.feasible F) :
    ∃ v, I.act (I.components F) v = true := by
  apply Classical.byContradiction
  intro no
  apply h
  rw [I.feasible_components]
  intro v
  have h' : ¬ I.act (I.components F) ((I.components F).rep v) = true :=
    fun hn => no ⟨_,hn⟩
  rw [I.act_rep] at h'
  change I.activeAt (I.components F) v = false
  cases hv : I.activeAt (I.components F) v <;> grind

theorem act_if_finished {F : I.Edges} (h : I.feasible F) (v : Fin I.n) :
    I.act (I.components F) v = false := by
  cases hv : I.act (I.components F) v with
  | false => rfl
  | true =>
    have hs := I.selected_active hv
    have he : (I.components F).rep v = v := of_decide_eq_true hs
    have hh := I.act_rep (I.components F) v
    rw [he,hv] at hh
    have hz := (I.feasible_components F).mp h v
    change I.activeAt (I.components F) v = false at hz
    grind

theorem rate_nonneg (B : I.Partition) (e : Fin I.m) : 0 ≤ I.rate B e :=
  rs_nonneg (fun _ _ => Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _))

theorem rate_internal (B : I.Partition) {e : Fin I.m} (h : B.cell (I.left e) (I.right e) = true) :
    I.rate B e = 0 := by
  apply rs_eq_zero
  intro v _
  have hu := B.fiber_stable v _ _ h
  simp [cutBit,hu]

theorem rate_external (B : I.Partition) {e : Fin I.m} (h : B.cell (I.left e) (I.right e) = false) :
    I.rate B e = ind (I.activeAt B (I.left e))+ind (I.activeAt B (I.right e)) := by
  have hne : B.rep (I.left e) ≠ B.rep (I.right e) := by
    intro he
    have := B.rep_eq.mp he
    grind
  let pay := fun x v => ind (I.act B v)*ind (B.fiber v x)
  have total : ∀ x, rs (List.finRange I.n) (pay x) = ind (I.activeAt B x) := by
    intro x
    rw [rs_one (a:=B.rep x)]
    · unfold pay
      rw [B.fiber_eq,B.refl,I.act_rep,ind_true,Rat.mul_one]
    · intro v hne
      cases hv : B.fiber v x with
      | false => simp [pay,hv]
      | true => exact False.elim (hne (B.fiber_mem.mp hv).symm)
  rw [← total,← total,← rs_add]
  apply rs_congr
  intro v _
  unfold pay cutBit
  cases ha : B.fiber v (I.left e) <;> cases hb : B.fiber v (I.right e) <;> simp
  exact False.elim (hne ((B.fiber_mem.mp ha).trans (B.fiber_mem.mp hb).symm))

theorem rate_cases (B : I.Partition) (e : Fin I.m) :
    I.rate B e = 0 ∨ I.rate B e = 1 ∨ I.rate B e = 2 := by
  cases h : B.cell (I.left e) (I.right e) with
  | true => exact Or.inl (I.rate_internal B h)
  | false =>
    rw [I.rate_external B h]
    cases I.activeAt B (I.left e) <;> cases I.activeAt B (I.right e) <;> simp <;> grind

theorem rate_sum (B : I.Partition) (F : I.Edges) :
    rs (List.finRange I.m) (fun e => ind (F e)*I.rate B e) =
      (I.compressed B).activeDegree F (I.act B) := by
  unfold rate
  simp only [← rs_smul]
  rw [rs_swap (f:=fun e v => ind (F e)*(ind (I.act B v)*ind (I.cutBit (B.fiber v) e)))]
  unfold activeDegree deg degree
  apply rs_congr
  intro v _
  rw [← rs_smul]
  apply rs_congr
  intro e _
  change ind (F e)*(ind (I.act B v)*ind (I.cutBit (B.fiber v) e)) =
    ind (I.act B v)*(ind (F e)*ind (I.cutBit (B.fiber v) e))
  grind
end Instance
end ConstrainedForest
