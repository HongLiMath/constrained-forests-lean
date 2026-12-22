import ProjectionPorts
/-! Apply the avoidance lemma on a graph block and lift the pair and both single-vertex deletions. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V U W C R : List α} {G T : Graph α}
    {a b c d e w x y z : α} {k : Nat}

variable {f : α → α}
namespace Projection
variable (h : Projection V G C f) (hj : Joins V G)
include h hj
theorem lift_one (hc : Intact C G) (ha : a ∈ C) (hn : a ∉ ports V C f) :
    Joins (without V a) G := by
  have he : ∀ W, without W a=removePath W [a] := by
    intro W
    simp [without,removePath]
  rw [he]
  apply h.lift_delete hj
  · intro x hx
    rw [List.mem_singleton.mp hx]
    exact ha
  · intro x hx
    rw [List.mem_singleton.mp hx]
    exact hn
  · rw [← he]
    exact hc.delete _ ha

theorem lift_pair (hc : Intact C G) (he : Usable C G a b) (ha : a ∉ ports V C f)
    (hb : b ∉ ports V C f) : SafeEdge V G a b := by
  refine ⟨⟨h.inside.incl _ he.left,h.inside.incl _ he.right,he.ne,he.edge,?_⟩,
    h.lift_one hj hc he.left ha,h.lift_one hj hc he.right hb⟩
  apply h.lift_delete hj _ _ he.joined
  · intro x hx
    rcases (show x=a ∨ x=b by simpa using hx) with rfl|rfl
    · exact he.left
    · exact he.right
  · intro x hx
    rcases (show x=a ∨ x=b by simpa using hx) with rfl|rfl <;> assumption

theorem escape (hd : V.Nodup) (hc : Intact C G) (hm : 22 ≤ C.length)
    (hp : (ports V C f).length ≤ 2) (he : InteriorRich C G (ports V C f)) :
    Evades V (safeEdges V G) 2 := by
  intro U _ hu
  let R := ports V C f ++ U
  let W := C.filter (fun x => decide (x ∈ R))
  have hr : InSet R W := fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hw : Subfamily C W := Subfamily.filtered hc.unique _
  have hn : W.length ≤ 4 := by
    have := length_included hw.unique hr
    unfold R at this
    rw [List.length_append] at this
    omega
  have hi : InSet W (ports V C f) := fun x hx => List.mem_filter.mpr
    ⟨(in_ports.mp hx).1,decide_eq_true (List.mem_append.mpr (.inl hx))⟩
  obtain ⟨a,b,hu',ha,hb⟩ := hc.escape_four hm hw hn hi he
  have hx := h.lift_pair hj hc hu' (fun hx => ha (hi _ hx)) (fun hx => hb (hi _ hx))
  have hh : ∀ x ∈ C, x ∉ W → x ∉ U := fun _ he' hn' hv =>
    hn' (List.mem_filter.mpr ⟨he',decide_eq_true (List.mem_append.mpr (.inr hv))⟩)
  exact ⟨a,hx.left,b,hx.right,(safe_iff hd).mpr hx,hh _ hu'.left ha,hh _ hu'.right hb⟩
end Projection
end ConstrainedForest.FG
