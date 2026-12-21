import Seed
/-! Two-terminal connectivity and decomposition at a last edge. -/
set_option autoImplicit false
namespace ConstrainedForest
namespace BSet
variable {α : Type} {A B M : BSet α}
theorem inl_sub (A B : BSet α) : sub A (cup A B) := fun _ h => by simp [cup,h]
theorem inr_sub (A B : BSet α) : sub B (cup A B) := fun _ h => by simp [cup,h]
theorem sub_cup (h : sub A M) (k : sub B M) : sub (cup A B) M := by
  intro v hv
  rcases (Bool.or_eq_true _ _).mp hv with hv | hv
  · exact h v hv
  · exact k v hv
theorem point_sub {n : Nat} {M : BSet (Fin n)} {v : Fin n} (hv : M v = true) :
    sub (Proper.singleton v) M := by
  intro d hd
  simp [Proper.singleton] at hd
  subst d
  exact hv
end BSet
namespace Instance
open BSet
variable (I : Instance)

def Links (F : I.Edges) (a b : I.Vertex) : Prop := (I.components F).cell a b = true

theorem links_iff (F : I.Edges) (a b : I.Vertex) :
    I.Links F a b ↔ ∀ S, I.misses F S → S a = S b := by
  constructor
  · exact fun h S hs => (I.components_spec F S).mpr hs _ _ h
  · intro h
    have hx := h _ ((I.components_spec F _).mp ((I.components F).stable_cell a))
    exact hx.symm.trans ((I.components F).refl a)

theorem links_refl (F : I.Edges) (a : I.Vertex) : I.Links F a a :=
  (I.components F).refl _

theorem links_symm {F : I.Edges} {a b : I.Vertex} (h : I.Links F a b) :
    I.Links F b a := (I.components F).symm h

theorem links_trans {F : I.Edges} {a b c : I.Vertex} (h : I.Links F a b)
    (g : I.Links F b c) : I.Links F a c := (I.components F).trans h g

theorem links_sub {F H : I.Edges} {a b : I.Vertex} (hs : sub F H)
    (h : I.Links F a b) : I.Links H a b := I.components_mono hs _ _ h

theorem links_join {F H : I.Edges} {a b c : I.Vertex} (h : I.Links F a b)
    (g : I.Links H b c) : I.Links (cup F H) a c :=
  I.links_trans (I.links_sub (inl_sub F H) h) (I.links_sub (inr_sub F H) g)

theorem links_cross {F : I.Edges} {a b : I.Vertex} (h : I.Links F a b)
    {S : I.Cut} (hs : S a ≠ S b) : ∃ e, F e = true ∧ I.crosses e S := by
  apply Classical.byContradiction
  intro hn
  apply hs
  apply (I.links_iff _ _ _).mp h S
  intro e he
  apply Classical.byContradiction
  exact fun hc => hn ⟨e,he,hc⟩

def other (e : Fin I.m) (b : I.Vertex) := if I.left e = b then I.right e else I.left e

def avoid (F : I.Edges) (v : I.Vertex) : I.Edges :=
  fun e => F e && decide (I.left e ≠ v) && decide (I.right e ≠ v)

theorem avoid_sub (F : I.Edges) (b : I.Vertex) : sub (I.avoid F b) F := by
  intro e he
  simp [avoid] at he
  exact he.1.1

theorem last_edge {F : I.Edges} {a b : I.Vertex} (h : I.Links F a b) (hd : a ≠ b) :
    ∃ e, F e = true ∧ I.avoid F b e = false ∧ I.Links (I.avoid F b) a (I.other e b) ∧
      I.Links (Proper.singleton e) (I.other e b) b := by
  let J := I.avoid F b
  have hn : ¬ I.Links J a b := by
    intro hl
    have hs := (I.links_iff _ _ _).mp hl (Proper.singleton b) (by
      intro e he
      simp [J,avoid] at he
      apply Bool.eq_iff_iff.mpr
      simp [Proper.singleton,he.1.2,he.2])
    simp [Proper.singleton,hd] at hs
  let S := (I.components J).cell a
  have ha : S a = true := (I.components J).refl _
  have hb : S b = false := Bool.eq_false_iff.mpr hn
  obtain ⟨e,he,hc⟩ := I.links_cross h (S:=S) (by rw [ha,hb]; decide)
  have hne : I.avoid F b e = false := by
    apply Bool.eq_false_iff.mpr
    intro hj
    exact hc ((I.components_spec J _).mp ((I.components J).stable_cell a) e hj)
  refine ⟨e,he,hne,?_⟩
  have hee : I.Links (Proper.singleton e) (I.left e) (I.right e) :=
    I.edge_connected (e:=e) (by simp [Proper.singleton])
  unfold crosses at hc
  unfold other
  split
  next hl =>
    rw [hl,hb] at hc
    refine ⟨show S (I.right e) = true by cases he' : S (I.right e) <;> grind,?_⟩
    rw [← hl]
    exact I.links_symm hee
  next hl =>
    have hr : I.right e = b := by
      apply Classical.byContradiction
      intro hh
      simp [avoid,he,hl,hh] at hne
    rw [hr,hb] at hc
    exact ⟨show S (I.left e) = true by cases he' : S (I.left e) <;> grind,hr ▸ hee⟩

theorem price_nonneg {F : I.Edges} {c : I.Point} (hc : ∀ e, F e = true → 0 ≤ c e) :
    0 ≤ I.priceOf F c := by
  have h := I.price_subset c hc (nil_sub F)
  rwa [I.zero_price] at h

theorem price_with_edge {F H : I.Edges} {c : I.Point} (hc : ∀ e, F e = true → 0 ≤ c e)
    (hs : sub H F) {e : Fin I.m} (he : F e = true) (ho : H e = false) :
    I.priceOf H c + c e ≤ I.priceOf F c := by
  have heq : I.priceOf (cup H (Proper.singleton e)) c = I.priceOf H c + I.priceOf (Proper.singleton e) c := by
    unfold priceOf pairCost
    rw [← rs_add]
    apply rs_congr
    intro d _
    by_cases hd : d = e
    · subst d; simp [integral,cup,ho,Proper.singleton]
    · have hbeq : (d == e) = false := by simp [hd]
      simp [integral,cup,hbeq,Proper.singleton]
  rw [I.point_price] at heq
  rw [← heq]
  exact I.price_subset c hc (sub_cup hs (point_sub he))
end Instance
end ConstrainedForest
