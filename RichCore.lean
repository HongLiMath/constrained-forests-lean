import RichCharge
/-! Removing a small cover cannot isolate too many children. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

variable [DecidableEq α] {f : α → α}
namespace Sparse
variable (s : Sparse V h w G t)
include s


theorem abundant (hu : Subfamily V U) (hc : Subfamily U C) (hl : C.length ≤ 10)
    (hm : 2*C.length+2 ≤ U.length)
    (he : ∀ a ∈ U, a ∉ C → ∀ b ∈ V, Adj G a b → b ∈ U) :
    ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ Adj G a b ∧ a ∉ C ∧ b ∉ C := by
  let S := removePath U C
  have hr := hu.trans (remove_sub hu.unique C)
  have hh := hu.trans hc
  have hb : ∀ a ∈ S, ∀ b ∈ V, Adj G a b → b ∈ S ∨ b ∈ C := by
    intro a ha b hv hab
    obtain ⟨ha',hn⟩ := mem_removePath.mp ha
    by_cases h' : b ∈ C
    · exact .inr h'
    · exact .inl (mem_removePath.mpr ⟨he _ ha' hn _ hv hab,h'⟩)
  apply Classical.byContradiction
  intro hn
  have h1 := s.boundary hr hh.incl hb
  have h2 := s.empty_bound hr (by
    intro a ha b hv hne hab
    obtain ⟨ha',hn'⟩ := mem_removePath.mp ha
    obtain ⟨hb',hn''⟩ := mem_removePath.mp hv
    exact hn ⟨a,ha',b,hb',hne,hab,hn',hn''⟩)
  have h3 := s.incoming hh hr hl
  have h4 := Rat.le_trans (s.external_le hr) s.top
  have h5 := s.tiny
  have hd := remove_length hu.unique hc
  have h6 := Rat.natCast_le_natCast.mpr (show C.length+2 ≤ (removePath U C).length by omega)
  rw [Rat.natCast_add,Rat.natCast_ofNat] at h6
  grind
theorem stable_evades (j : Intact V G) (hm : 6 ≤ V.length) : Evades V (safeEdges V G) 2 := by
  apply j.evades_two hm
  intro C hc hl
  exact s.abundant ⟨s.unique,whole _⟩ hc (by omega) (by omega) (fun _ _ _ _ hv _ => hv)

theorem large_escapes (hj : Joins V G) (j : Intact U G) (hu : Subfamily V U)
    (hm : 22 ≤ U.length) : Evades V (safeEdges V G) 2 := by
  obtain ⟨R,g,hp,hi,hr⟩ := j.hull (by omega) hu s.unique hj
  have h1 : U.length ≤ R.length := length_included hi.unique hi.incl
  apply hp.escape hj s.unique hr (by omega) (s.two_ports hp)
  intro C hc hc' hl
  exact s.abundant hp.inside hc hl (by omega) (fun _ ha hn _ hv he =>
    hp.closed ha (fun hm' => hn (hc' _ hm')) hv he)

end Sparse
end ConstrainedForest.Cuts
