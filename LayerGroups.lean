import LayerShift
/-! Collect the edges by the layer of the first end. Only edges whose
second end stays in that layer require a local improvement test. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Planar Layers

variable {α β : Type}
def classes [DecidableEq β] (xs : List α) (g : α → β) := reps Eq (xs.map g)
theorem sum_classes [DecidableEq β] (xs : List α) (g : α → β) (f : α → Rat) :
    rs (classes xs g) (fun b => rs (xs.filter (fun a => decide (g a=b))) f) = rs xs f := by
  simp only [rs_filter]
  rw [rs_swap]
  apply rs_congr
  intro a ha
  have hm : g a ∈ classes xs g := by
    obtain ⟨b,hb,he⟩ := reps_cover Eq (xs.map g) (List.mem_map.mpr ⟨a,ha,rfl⟩) rfl
    rw [he]; exact hb
  unfold classes at hm ⊢
  rw [rs_single (reps_nodup Eq _ (fun _ _ => rfl)) hm]
  · rw [decide_eq_true rfl,ind_true,Rat.one_mul]
  · intro b _ hb
    rw [decide_eq_false (Ne.symm hb),ind_false,Rat.zero_mul]

namespace Anchors
variable {n : Nat} (A : Anchors α n) (b : Rat)
def kind (e : Leg α) := layer b (A.r e.x)
def group (s : Rat) := A.G.filter (fun e => decide (A.kind b e = s))
def short (s : Rat) (e : Leg α) := decide (0 < s ∧ layer b (A.r e.y) = s ∧ e.len ≤ s)
def estimate (e : Leg α) := 320060*e.len + 80014*A.breakCost b e

variable {A b} {e : Leg α} {s : Rat}
theorem in_group : e ∈ A.group b s ↔ e ∈ A.G ∧ layer b (A.r e.x) = s := by
  simp [group,kind]
theorem layer_bounds (hb : 1 ≤ b) (hc : b < 2) {x : Rat}
    (hx : 0 ≤ x) (hs : layer b x = s) : s ≤ x ∧ x ≤ 2*s := by
  subst s
  by_cases he : 0 < x
  · have hk := (layer_span hb hc he).2
    exact ⟨Rat.le_of_lt hk.1,hk.2⟩
  rw [Rat.le_antisymm (Rat.not_lt.mp he) hx,Layers.zero]
  decide +kernel

theorem short_local (hb : 1 ≤ b) (hc : b < 2)
    (he : e ∈ (A.group b s).filter (A.short b s)) : A.Local s e := by
  obtain ⟨hg,hh⟩ := List.mem_filter.mp he
  obtain ⟨hm,hx⟩ := in_group.mp hg
  obtain ⟨_,hy,hl⟩ := of_decide_eq_true hh
  have ha := layer_bounds hb hc (A.nn _) hx
  have hd := layer_bounds hb hc (A.nn _) hy
  exact ⟨hm,ha.1,ha.2,hd.1,hd.2,hl⟩

theorem long_bound (hb : 1 ≤ b) (hc : b < 2) (he : e ∈ A.group b s)
    (hl : A.short b s e ≠ true) {F : α → Fin n} (hf : A.Eligible F) :
    A.cost F e ≤ A.estimate b e := by
  obtain ⟨hm,hx⟩ := in_group.mp he
  have ht := A.coarse_cost hm hf
  have hn := A.length_nn hm
  unfold estimate
  by_cases hy : layer b (A.r e.y) = s
  · have hx' := layer_bounds hb hc (A.nn _) hx
    have hy' := layer_bounds hb hc (A.nn _) hy
    have hd : s ≤ e.len := Rat.not_lt.mp (fun h => hl (decide_eq_true
      ⟨le_lt hn h,hy,Rat.le_of_lt h⟩))
    have := A.charge_nn b e
    grind
  · have := A.separated_charge (e:=e) hb hc (fun h => hy (h.symm.trans hx))
    grind

theorem choose_map (A : Anchors α n) (hd : Padded A.P A.u) (hb : 1 ≤ b) (hc : b < 2) (s : Rat) :
    ∃ F, A.Valid F ∧ rs ((A.group b s).filter (A.short b s)) (A.cost F) ≤
      320060*span ((A.group b s).filter (A.short b s)) := by
  by_cases hs : 0 < s
  · exact A.layer_price hd hs (fun _ he => short_local hb hc he)
  · refine ⟨A.m,A.initial_valid,?_⟩
    have h0 : (A.group b s).filter (A.short b s) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      exact hs (of_decide_eq_true (List.mem_filter.mp ha).2).1
    rw [h0]
    change (0:Rat) ≤ 320060*0
    decide +kernel
end Anchors
end ConstrainedForest
