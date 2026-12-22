import ConnectedCenters
/-! An outside edge remains usable after excluding both contacts and both attachment vertices of a graph block. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V U W C R : List α} {G T : Graph α}
    {a b c d e w x y z : α} {k : Nat}

def InteriorRich (V : List α) (G : Graph α) (U : List α) :=
  ∀ C, Subfamily V C → InSet C U → C.length ≤ 10 →
    ∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ Adj G a b ∧ a ∉ C ∧ b ∉ C

theorem Dominating.delete_pair (h : Dominating V G U) (hs : InSet V C)
    (hi : InSet C U) (hj : Joins C G) (ha : a ∉ C) (hb : b ∉ C) :
    Joins (exceptPair V a b) G := by
  apply hj.attach
  · intro x hx
    exact in_exceptPair.mpr ⟨hs _ hx,fun he => ha (he ▸ hx),fun he => hb (he ▸ hx)⟩
  · intro x hx hn
    obtain ⟨y,hy,hxy⟩ := h _ (in_exceptPair.mp hx).1 (fun he => hn (hi _ he))
    exact ⟨y,hi _ hy,hxy⟩

theorem Intact.escape_four (h : Intact V G) (hm : 22 ≤ V.length)
    (hu : Subfamily V U) (hn : U.length ≤ 4) (hi : InSet U R) (he : InteriorRich V G R) :
    ∃ a b, Usable V G a b ∧ a ∉ U ∧ b ∉ U := by
  by_cases ht : Hits V (safeEdges V G) U
  · have hd : Dominating V G U := fun x hx hx' => h.some_center (by omega) ht hx hx'
    obtain ⟨x,hx,_⟩ := fresh_from (U:=U) h.unique (by omega)
    obtain ⟨C,hc,hcu,hj,hl⟩ := hd.join h.joins h.unique hu hn hx
    obtain ⟨a,ha,b,hb,hne,hab,hau,hbu⟩ := he C hc (fun _ hv => hcu _ (hi _ hv)) hl
    exact ⟨a,b,⟨ha,hb,hne,hab,hd.delete_pair hc.incl hcu hj hau hbu⟩,
      fun hx => hau (hcu _ hx),fun hy => hbu (hcu _ hy)⟩
  · apply Classical.byContradiction
    intro hh
    apply ht
    intro a ha b hb hab
    exact Classical.or_iff_not_imp_left.mpr fun hn => Classical.byContradiction fun hn' =>
      hh ⟨a,b,((safe_iff h.unique).mp hab).toUsable,hn,hn'⟩
end ConstrainedForest.FG
