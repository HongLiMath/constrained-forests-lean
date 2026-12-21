import Active
/-! A rational minimum-slack growth event. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet
variable {α : Type}

def argmin (w : α → Rat) : List α → Option α
  | [] => none
  | x::xs => match argmin w xs with
    | none => some x
    | some y => if w x ≤ w y then some x else some y

theorem argmin_empty {w : α → Rat} {xs : List α} : argmin w xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [argmin]
  | cons a xs =>
    rw [argmin]
    cases argmin w xs with
    | none => simp
    | some y => simp; split <;> simp

theorem argmin_spec {w : α → Rat} {xs : List α} {x : α}
    (h : argmin w xs = some x) : x ∈ xs ∧ ∀ y ∈ xs, w x ≤ w y := by
  induction xs generalizing x with
  | nil => simp [argmin] at h
  | cons a xs ih =>
    rw [argmin] at h
    cases he : argmin w xs with
    | none =>
      rw [he] at h
      have := argmin_empty.mp he
      subst xs
      cases h
      exact ⟨by simp,fun y hy => by simp at hy; subst y; exact Rat.le_refl⟩
    | some b =>
      obtain ⟨hb,hbest⟩ := ih he
      rw [he] at h
      change (if w a ≤ w b then some a else some b) = some x at h
      split at h
      next hle =>
        cases h
        refine ⟨by simp,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with hy | hy
        · subst y; exact Rat.le_refl
        · exact Rat.le_trans hle (hbest y hy)
      next hle =>
        cases h
        refine ⟨by simp [hb],?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with hy | hy
        · subst y; grind
        · exact hbest y hy

theorem argmin_exists {w : α → Rat} {xs : List α} (h : ∃ x, x ∈ xs) :
    ∃ x, argmin w xs = some x := by
  cases he : argmin w xs with
  | some x => exact ⟨x,rfl⟩
  | none =>
    have hh := argmin_empty.mp he
    subst xs
    simp at h

namespace Instance
variable (I : Instance)

structure EventState where
  F : I.Edges
  d : I.Point

namespace EventState
variable {I : Instance} (s : I.EventState)
def B : I.Partition := I.components s.F
def r (e : Fin I.m) : Rat := I.rate s.B e
def enabled (M : I.Edges) (e : Fin I.m) : Bool :=
  M e && !s.B.cell (I.left e) (I.right e) && (decide (s.d e = 0) || decide (0 < s.r e))
def eligible (M : I.Edges) : List (Fin I.m) := (List.finRange I.m).filter (s.enabled M)
def waitFor (e : Fin I.m) : Rat := if s.d e = 0 then 0 else s.d e/s.r e
def choose (M : I.Edges) : Option (Fin I.m) := argmin s.waitFor (s.eligible M)

structure Ok (M : I.Edges) : Prop where
  restricted : sub s.F M
  nonneg : ∀ e, M e = true → 0 ≤ s.d e
  tight : ∀ e, s.F e = true → s.d e = 0

theorem eligible_iff (M : I.Edges) (e : Fin I.m) :
    e ∈ s.eligible M ↔ M e = true ∧ s.B.cell (I.left e) (I.right e) = false ∧
      (s.d e = 0 ∨ 0 < s.r e) := by
  simp [eligible,enabled,mem_all,and_assoc]

theorem progressing {M : I.Edges} (hm : I.feasible M) (hf : ¬ I.feasible s.F) :
    ∃ e, s.choose M = some e := by
  obtain ⟨a,ha⟩ := I.act_if_unfinished hf
  obtain ⟨e,he,hc⟩ := hm ((s.B).fiber a) ha
  have hh : s.B.cell (I.left e) (I.right e) = false := by
    cases k : s.B.cell (I.left e) (I.right e) with
    | false => rfl
    | true => exact False.elim (hc (s.B.fiber_stable a _ _ k))
  have hrate : 0 < s.r e := by
    have hn := rs_ge (xs:=List.finRange I.n)
      (f:=fun v => ind (I.act s.B v)*ind (I.cutBit (s.B.fiber v) e))
      (fun _ _ => Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _)) (mem_all a)
    dsimp only at hn
    change I.act s.B a = true at ha
    rw [ha,(I.cutBit_iff _ _).mpr hc,ind_true,Rat.mul_one] at hn
    change 1 ≤ s.r e at hn
    grind
  exact argmin_exists ⟨e,(s.eligible_iff M e).mpr ⟨he,hh,Or.inr hrate⟩⟩

theorem wait_spec {M : I.Edges} (hok : s.Ok M) {e : Fin I.m} (he : e ∈ s.eligible M) :
    0 ≤ s.waitFor e ∧ s.waitFor e * s.r e = s.d e := by
  obtain ⟨h1,_,h3⟩ := (s.eligible_iff _ _).mp he
  have h0 := hok.nonneg e h1
  unfold waitFor
  split
  next h => rw [h,Rat.zero_mul]; exact ⟨Rat.le_refl,rfl⟩
  next h =>
    have hr : 0 < s.r e := by grind
    have heq : s.d e/s.r e*s.r e = s.d e := Rat.div_mul_cancel (by grind)
    exact ⟨Rat.le_of_mul_le_mul_right (by rw [heq,Rat.zero_mul]; exact h0) hr,heq⟩

def after (e : Fin I.m) : I.EventState where
  F := cup s.F (Proper.singleton e)
  d u := s.d u - s.waitFor e*s.r u

theorem step_old (e : Fin I.m) : sub s.F (s.after e).F := by
  intro d hd; simp [after,cup,hd]

theorem step_new (e : Fin I.m) : (s.after e).F e = true := by
  simp [after,cup,Proper.singleton]

theorem step_refines (e : Fin I.m) : s.B.refines (s.after e).B := I.components_mono (s.step_old e)

theorem chosen_gt {M : I.Edges} {e : Fin I.m} (h : s.choose M = some e) :
    s.F e = false ∧ M e = true ∧ card s.F < card (s.after e).F := by
  obtain ⟨h₁,h₂,_⟩ := (s.eligible_iff M e).mp (argmin_spec h).1
  have hold : s.F e = false := by
    cases he : s.F e with
    | false => rfl
    | true =>
      have hg : s.B.cell (I.left e) (I.right e) = true := I.edge_connected he
      grind
  exact ⟨hold,h₁,card_strict (s.step_old e) (s.step_new e) hold⟩

theorem step_cost {M : I.Edges} (hok : s.Ok M) {e : Fin I.m}
    (h : s.choose M = some e) (d : Fin I.m) (hd : M d = true) :
    s.waitFor e * s.r d ≤ s.d d := by
  obtain ⟨he,hmin⟩ := argmin_spec h
  by_cases hr : 0 < s.r d
  · have hsep : s.B.cell (I.left d) (I.right d) = false := by
      cases hu : s.B.cell (I.left d) (I.right d) with
      | false => rfl
      | true =>
        have hzero : s.r d = 0 := I.rate_internal _ hu
        grind
    have hd' := (s.eligible_iff M d).mpr ⟨hd,hsep,Or.inr hr⟩
    have hl := Rat.mul_le_mul_of_nonneg_right (hmin d hd') (Rat.le_of_lt hr)
    rwa [(s.wait_spec hok hd').2] at hl
  · have hz : 0 ≤ s.r d := I.rate_nonneg _ _
    have h0 : s.r d = 0 := by grind
    rw [h0,Rat.mul_zero]
    exact hok.nonneg d hd

theorem step_ok {M : I.Edges} (hok : s.Ok M) {e : Fin I.m}
    (h : s.choose M = some e) : (s.after e).Ok M := by
  have hme := (s.chosen_gt h).2.1
  constructor
  · intro d hd
    simp [after,cup,Proper.singleton] at hd
    rcases hd with hd | hd
    · exact hok.restricted d hd
    · subst d; exact hme
  · intro d hd
    have hcost := s.step_cost hok h d hd
    change 0 ≤ s.d d - s.waitFor e*s.r d
    grind
  · intro d hd
    simp [after,cup,Proper.singleton] at hd
    change s.d d-s.waitFor e*s.r d = 0
    rcases hd with hd | hd
    · have hz := hok.tight d hd
      have hr : s.r d = 0 := I.rate_internal _ (I.edge_connected hd)
      rw [hz,hr,Rat.mul_zero]
      grind
    · subst d
      rw [(s.wait_spec hok (argmin_spec h).1).2]
      rw [Rat.sub_eq_add_neg,Rat.add_neg_cancel]

end EventState
end Instance
end ConstrainedForest
