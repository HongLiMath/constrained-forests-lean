import CoverageRound
/-! Two rounds of covering. The purchases are explicit and cost at most 24 times the scaled capacity cost. -/
set_option autoImplicit false
namespace ConstrainedForest.Circular
open BSet FG Rect
variable {α β : Type} (V : List α) (r : α → Nat) (P : List β) (e : β → Edge α)
  (c w : β → Rat) (t : Rat) (U : List (BSet α))

variable [DecidableEq α] [DecidableEq β]

def twice (T : Graph α) (E : CircuitFinder) (x : α) :=
  let S := pay V P e c w t (shoreMenu V T) (T++T) E x
  S ++ pay V P e c w t (shoreMenu V T) (secure V T (S.map e)) E x

variable {V r P e c w t U} {A : BSet α} {p : β} {x y z : α} {b : Bool} {W : Window}

variable {G T : Graph α} {E : CircuitFinder} {B : BSet α} {S : List β}

theorem two_rounds (ha : Asinowski) (he : Hierholzer E) (ht : 0 < t)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hc : ∀ p ∈ P, 0 ≤ c p)
    (hs : ∀ p ∈ P, (e p).1 ∈ V ∧ (e p).2 ∈ V) (hx : x ∈ V) (h : FG.Tree V T) :
    let S := twice V P e c w t T E x
    (∀ p ∈ S, p ∈ P) ∧ t*rs S c ≤ 24*rs P (fun p => w p*c p) ∧
      ∀ A, Stable (S.map e) A → (width T A=1 → mass P e w A < t) ∧
        (width T A=2 → mass P e w A < 2*t) := by
  let S := pay V P e c w t (shoreMenu V T) (T++T) E x
  obtain ⟨h1,h2,h3⟩ := one_pass ha he ht hw hc hs hx h (double_all h)
  have hs' : Supported V (S.map e) := supported hs h1
  have hh (A : BSet α) (hy : Stable (S.map e) A) (ha : width T A=1) :
      mass P e w A < t := h3 _ (by omega) (by omega) (by rw [width_append,ha];decide) hy
  obtain ⟨k1,k2,k3⟩ := one_pass ha he ht hw hc hs hx h (h.protected_graph hs')
  refine ⟨fun _ hp => (List.mem_append.mp hp).elim (h1 _) (k1 _),?_,?_⟩
  · rw [twice,rs_append]
    exact (show ∀ a b c t : Rat, t*a ≤ 12*c → t*b ≤ 12*c → t*(a+b) ≤ 24*c
      by intros;grind) _ _ _ _ h2 k2
  · intro A hA
    rw [twice,List.map_append] at hA
    have hu : Stable (S.map e) A := hA.subset fun _ hp => List.mem_append.mpr (.inl hp)
    refine ⟨hh A hu,?_⟩
    intro hl
    by_cases hg : width (secure V T (S.map e)) A ≤ 2
    · have hd := k3 A (by omega) (by omega) hg
        (hA.subset fun _ hp => List.mem_append.mpr (.inr hp))
      exact (show ∀ a b : Rat, a < b → 0 < b → a < 2*b by intros;grind) _ _ hd ht
    · obtain ⟨B,hB,hC,hb,hc'⟩ := h.bridge_decomposition hs' hl hu (by omega)
      exact (show ∀ x y z t : Rat, x ≤ y+z → y < t → z < t → x < 2*t by intros;grind)
        _ _ _ _ (split_mass hw e A B) (hh B hB hb) (hh _ hC hc')

#print axioms two_rounds
end ConstrainedForest.Circular
