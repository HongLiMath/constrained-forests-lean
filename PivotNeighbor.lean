import GrowRemainder
/-! When the reserved neighbor separates the graph, exchange it for another and enlarge the remainder. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V U W C R : List α} {G T : Graph α}
    {a b c d e w x y z : α} {k : Nat}

namespace Remainder
variable (h : Remainder V G w z y U) (hg : Intact V G) (hw : w ∈ V)
include h hg hw

theorem enlarge (ha : a ∈ exceptPair V w y) (hn : a ∉ U) :
    ∃ b c, Remainder V G w z b (c::U) := by
  by_cases ht : ∃ x ∈ U, ∃ c ∈ exceptPair V w y, c ∉ U ∧ Adj G x c
  · obtain ⟨x,hx,c,hc,hcu,hxc⟩ := ht
    obtain ⟨hv,hcw,hcy⟩ := in_exceptPair.mp hc
    exact ⟨y,c,h.grow hx hv hxc hcu hcw h.reserve h.other h.neighbor h.out (Ne.symm hcy)⟩
  have hzw : z ∈ without V w := (mem_without.mpr
    ⟨h.inside.incl _ h.contains,fun he => h.avoids (he ▸ h.contains)⟩)
  obtain ⟨x,_,c,hc,hx,hcu,hxc⟩ := (hg.delete w hw).cross_to hzw
    (mem_without.mpr ⟨h.reserve,h.other⟩) h.contains h.out
  obtain ⟨hc1,hc2⟩ := mem_without.mp hc
  have hcy : c=y := Classical.byContradiction fun he =>
    ht ⟨x,hx,c,in_exceptPair.mpr ⟨hc1,hc2,he⟩,hcu,hxc⟩
  subst c
  obtain ⟨hav,haw,hay⟩ := in_exceptPair.mp ha
  obtain ⟨d,_,b,hb,hd,hbu,hdb⟩ := (hg.delete y h.reserve).cross_to
    (mem_without.mpr ⟨hw,Ne.symm h.other⟩) (mem_without.mpr ⟨hav,hay⟩)
    (show w ∈ w::U from List.mem_cons_self) (by simp [haw,hn])
  obtain ⟨hbv,hby⟩ := mem_without.mp hb
  have hbw : b ≠ w := fun he => hbu (List.mem_cons.mpr (.inl he))
  have hbo : b ∉ U := fun he => hbu (List.mem_cons_of_mem _ he)
  have hdw : d=w := (List.mem_cons.mp hd).resolve_right fun he =>
    ht ⟨d,he,b,in_exceptPair.mpr ⟨hbv,hbw,hby⟩,hbo,hdb⟩
  subst d
  exact ⟨b,y,h.grow hx h.reserve hxc h.out h.other hbv hbw hdb hbo hby⟩

theorem finish (hk : V.length ≤ U.length+k) :
    ∃ b, Usable V G w b ∧ b ≠ z := by
  induction k generalizing y U with
  | zero | succ k ih =>
    by_cases he : InSet U (exceptPair V w y)
    · exact ⟨y,⟨hw,h.reserve,Ne.symm h.other,h.neighbor,
        h.joined.same_nodes he h.supported⟩,fun hz => h.out (hz.symm ▸ h.contains)⟩
    · have ht : ∃ a ∈ exceptPair V w y, a ∉ U := by
        apply Classical.byContradiction
        exact fun hn => he (fun a ha => Classical.byContradiction fun hx => hn ⟨a,ha,hx⟩)
      obtain ⟨a,ha,hn⟩ := ht
      obtain ⟨b,c,hr⟩ := h.enlarge hg hw ha hn
      first
      | have hv := hr.inside.size; rw [List.length_cons] at hv; omega
      | exact ih hr (by rw [List.length_cons]; omega)
end Remainder
end ConstrainedForest.FG
