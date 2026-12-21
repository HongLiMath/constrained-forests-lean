import LayerGroups
/-! Assemble simultaneous labelings of all layers and sum both types of charges. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Planar Layers
variable {α : Type} {n : Nat}
namespace Anchors
variable (A : Anchors α n) {b : Rat}
def splice (b : Rat) (F : Rat → α → Fin n) (x : α) := F (layer b (A.r x)) x
theorem joined {F : Rat → α → Fin n} (hf : ∀ s, A.Valid (F s)) :
    A.Valid (A.splice b F) :=
  ⟨fun x => (hf _).1 x,fun a ha => (hf _).2 a ha⟩

theorem per_group (hb : 1 ≤ b) (hc : b < 2) (s : Rat)
    {F : Rat → α → Fin n} (hf : ∀ t, A.Valid (F t))
    (ht : rs ((A.group b s).filter (A.short b s)) (A.cost (F s)) ≤
      320060*span ((A.group b s).filter (A.short b s))) :
    rs (A.group b s) (A.cost (A.splice b F)) ≤ rs (A.group b s) (A.estimate b) := by
  rw [rs_parts _ (A.short b s) (A.cost _),rs_parts _ (A.short b s) (A.estimate b)]
  apply price_add
  · have eq : rs ((A.group b s).filter (A.short b s)) (A.cost (A.splice b F)) =
        rs ((A.group b s).filter (A.short b s)) (A.cost (F s)) := by
      apply rs_congr
      intro e he
      obtain ⟨hh,hs⟩ := List.mem_filter.mp he
      unfold cost splice
      rw [(in_group.mp hh).2,(of_decide_eq_true hs).2.1]
    rw [eq]
    refine Rat.le_trans ht ?_
    · unfold span
      rw [← rs_smul]
      apply rs_mono
      intro e _
      unfold estimate
      have := A.charge_nn b e
      grind
  · apply rs_mono
    intro e he
    obtain ⟨hg,hs⟩ := List.mem_filter.mp he
    exact long_bound hb hc hg (by intro h; rw [h] at hs; contradiction) (A.joined hf).1

theorem low_cost (hd : Padded A.P A.u) :
    ∃ F, A.Valid F ∧ rs A.G (A.cost F) ≤ 1000000*span A.G := by
  obtain ⟨b,h1,hc,hm⟩ := A.good_shift
  have hb := Rat.le_of_lt h1
  let F := fun s => Classical.choose (A.choose_map hd hb hc s)
  have hh := fun s => Classical.choose_spec (A.choose_map hd hb hc s)
  have hf : ∀ s, A.Valid (F s) := fun s => (hh s).1
  refine ⟨_,A.joined (b:=b) hf,Rat.le_trans (b:=rs A.G (A.estimate b)) ?_ ?_⟩
  · rw [← sum_classes A.G (A.kind b),← sum_classes A.G (A.kind b) (A.estimate b)]
    exact rs_mono (fun s _ => A.per_group hb hc s hf (hh s).2)
  · have hn : 0 ≤ span A.G := rs_nonneg (fun _ he => A.length_nn he)
    unfold estimate
    rw [rs_add,rs_smul,rs_smul]
    unfold span at *
    grind
end Anchors

theorem Dominates.low_cost {P : Mask n} {u d : Table n} {G : List (Leg α)}
    {site : Fin n → α} (h : Dominates P d site G) (hn : ∃ a, P a = true)
    (hi : ∀ a b, site a = site b → a=b) (hd : ∀ a, P a = true → d a a = 0)
    (hu : ∀ a b, P a = true → P b = true → u a b ≤ d a b)
    (hp : Pseudo P u) (hq : Padded P u) :
    ∃ F : α → Fin n, (∀ x, P (F x) = true) ∧ (∀ a, P a = true → F (site a) = a) ∧
      rs G (fun e => u (F e.x) (F e.y)) ≤ 1000000*span G := by
  obtain ⟨f,hs⟩ := h.stamp hn hd hu
  obtain ⟨m,hm,hf,hb⟩ := hs.anchor hn hi
  let A : Anchors α n := ⟨P,u,site,G,f,m,hp,hs,hm,hf,hb⟩
  obtain ⟨F,hv,hc⟩ := A.low_cost hq
  exact ⟨F,fun x => (hv.1 x).1,hv.2,hc⟩
end ConstrainedForest
