import SparseBoundary
/-! A nonempty attachment consumes at least nine tenths of an external degree. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

variable [DecidableEq α] {f : α → α}
namespace Sparse
variable (s : Sparse V h w G t)
include s


theorem port_cost (j : Projection V G C f) (hx : x ∈ ports V C f) :
    9 ≤ 10 * rs (fibers V f x) (out h w V) := by
  obtain ⟨hc,hn⟩ := in_ports.mp hx
  have hv := j.inside.incl _ hc
  have hr : Subfamily V (fibers V f x) := Subfamily.filtered s.unique _
  have he : ∀ y ∈ fibers V f x, ∀ z ∈ V, Adj G y z → z ∈ fibers V f x ∨ z ∈ [x] := by
    intro y hy z hz hyz
    obtain ⟨hy',hyn,hf⟩ := in_fibers.mp hy
    have he' : f z = x := by
      apply Decidable.byContradiction
      intro hn'
      have hc' := j.exits _ hy' _ hz hyz (fun hh => hn' (hh.symm.trans hf))
      exact hyn ((j.fixes y hc').symm.trans hf)
    by_cases hh : z=x
    · exact .inr (List.mem_singleton.mpr hh)
    · exact .inl (in_fibers.mpr ⟨hz,hh,he'⟩)
  have hb := s.boundary hr (one_in hv) he
  have hh : Subfamily V (fibers V f x ++ [x]) := by
    refine ⟨List.nodup_append.mpr ⟨hr.unique,by simp,?_⟩,append_in hr.incl (one_in hv)⟩
    intro a ha b hb' he'
    exact (in_fibers.mp ha).2.1 (he'.trans (List.mem_singleton.mp hb'))
  have h1 := s.lower _ hr hn
  have h2 := s.lower _ hh ⟨x,List.mem_append.mpr (.inr (by simp))⟩
  have h3 := s.merge hr.incl (one_in hv) h
  rw [s.one hv h] at h3
  have h4 := s.peak _ hv
  have h5 := s.tiny
  grind

end Sparse
end ConstrainedForest.Cuts
