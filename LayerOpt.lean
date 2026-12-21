import Repaint
/-! A local minimizer exists even when vertex labels range over an
infinite ambient type. Only finitely many edges contribute. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Planar
variable {α β : Type} {n : Nat}

theorem sum_values (ps : List Rat) (xs : List α) :
    ∃ zs : List Rat, ∀ f : α → Rat, (∀ x ∈ xs, f x ∈ ps) → rs xs f ∈ zs := by
  induction xs with
  | nil => exact ⟨[0],fun _ _ => List.mem_cons_self⟩
  | cons a xs ih =>
    obtain ⟨zs,hz⟩ := ih
    refine ⟨ps.flatMap (fun r => zs.map (r+·)),?_⟩
    intro f hf
    exact List.mem_flatMap.mpr ⟨f a,hf a List.mem_cons_self,
      List.mem_map.mpr ⟨_,hz f (fun _ h => hf _ (List.mem_cons_of_mem _ h)),rfl⟩⟩

theorem finite_minimum {R : β → Prop} (f : β → Rat) (h : ∃ x, R x)
    {ps : List Rat} (hp : ∀ x, R x → f x ∈ ps) :
    ∃ x, R x ∧ ∀ y, R y → f x ≤ f y := by
  classical
  let feasible := fun z => decide (∃ x, R x ∧ f x = z)
  have hs : ∀ x, R x → f x ∈ ps.filter feasible := fun x hx =>
    List.mem_filter.mpr ⟨hp x hx,decide_eq_true ⟨x,hx,rfl⟩⟩
  obtain ⟨x,hx⟩ := h
  obtain ⟨a,ha⟩ := argmin_exists (w:=id) ⟨_,hs x hx⟩
  obtain ⟨hb,hc⟩ := argmin_spec ha
  obtain ⟨z,hz,rfl⟩ := of_decide_eq_true (List.mem_filter.mp hb).2
  exact ⟨z,hz,fun y hy => hc _ (hs y hy)⟩

namespace Anchors
variable (A : Anchors α n)
def Local (s : Rat) (e : Leg α) :=
  e ∈ A.G ∧ s ≤ A.r e.x ∧ A.r e.x ≤ 2*s ∧ s ≤ A.r e.y ∧ A.r e.y ≤ 2*s ∧ e.len ≤ s

theorem minimize (E : List (Leg α)) :
    ∃ F, A.Valid F ∧ ∀ f, A.Valid f → rs E (A.cost F) ≤ rs E (A.cost f) := by
  let ps := (allPairs n).map (fun p => A.u p.1 p.2)
  obtain ⟨zs,hz⟩ := sum_values ps E
  apply finite_minimum (ps:=zs) (fun F => rs E (A.cost F)) ⟨_,A.initial_valid⟩
  intro F _
  apply hz
  intro e _
  exact List.mem_map.mpr ⟨(F e.x,F e.y),by simp [allPairs,mem_all],rfl⟩

variable {A} {F : α → Fin n} {s t : Rat} {Q : Patch n} {e : Leg α}
theorem Local.bound (h : A.Local s e) (hf : A.Eligible F) : A.cost F e ≤ 160030*s := by
  have := A.coarse_cost h.1 hf
  have := h.2
  grind

namespace Repaint
variable (B : A.Repaint s Q)
def applyAt (F : α → Fin n) (t : Rat) (x : α) :=
  if s ≤ A.r x ∧ B.hit x ≤ t then B.image x else F x

theorem valid (hf : A.Valid F) (hs : 0 < s) (ht : t ≤ 4*s) : A.Valid (B.applyAt F t) := by
  constructor
  · intro x
    rw [applyAt]; split
    next he => exact B.near x he.1 (Rat.le_trans he.2 ht)
    · exact hf.1 x
  · intro a ha
    have hn : ¬s ≤ A.r (A.site a) := by rw [A.zero ha]; exact Rat.not_le.mpr hs
    rw [applyAt,if_neg (fun h => hn h.1),hf.2 _ ha]

theorem hits (F : α → Fin n) {x : α} (hx : s ≤ A.r x) (ht : ¬ t < B.hit x) :
    B.applyAt F t x = B.image x := if_pos ⟨hx,Rat.not_lt.mp ht⟩
theorem misses (F : α → Fin n) {x : α} (ht : t < B.hit x) :
    B.applyAt F t x = F x := if_neg (fun h => Rat.not_lt.mpr h.2 ht)

def credit (A : Anchors α n) (F : α → Fin n) (Q : Patch n) (e : Leg α) :=
  ind (Q.keep (A.m e.x))*A.cost F e
def penalty (t : Rat) (e : Leg α) :=
  160030*s*ind (over (B.hit e.x) (B.hit e.y) t)

theorem credit_le (A : Anchors α n) (hf : A.Eligible F) (Q : Patch n) (e : Leg α) :
    credit A F Q e ≤ A.cost F e := by
  rw [credit]
  cases Q.keep (A.m e.x) with
  | true => rw [ind_true,Rat.one_mul]; exact Rat.le_refl
  | false => rw [ind_false,Rat.zero_mul]; exact A.metric.nn _ _ (hf e.x).1 (hf e.y).1
end Repaint
end Anchors
end ConstrainedForest
