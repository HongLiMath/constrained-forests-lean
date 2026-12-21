import AtomGrouping
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ConstrainedForest.Planar
/-! Assemble the planar split representation using only the representation theorem for connected crossing families. -/
namespace Splits
variable {n : Nat} {P : Mask n} {s : List (Mask n)}

theorem assemble (hn : ∀ W ∈ s, Nontrivial P W)
    (hp : ∀ t : List (Mask n), t.Sublist s → Connected P t → Polygon P t) :
    Tree P s := by
  suffices ∀ k, ∀ t : List (Mask n), t.Sublist s → t.length < k → Tree P t from
    this (s.length+1) s (.refl _) (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro t _ ht; omega
  | succ k ih =>
    intro t hs hl
    by_cases hc : Connected P t
    · exact .cell (hp t hs hc)
    obtain ⟨u,v,a,b,hu,hv,hm,hn',he,ha,hb,hw⟩ :=
      separate (fun W h => hn W (hs.subset h)) hc
    exact .order (.glue (ih u (hu.trans hs) (by omega)) (ih v (hv.trans hs) (by omega))
      ha hb hw) he

#print axioms assemble
end Splits
end ConstrainedForest.Planar
