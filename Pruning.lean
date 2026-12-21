import Components
/-! Deterministic feasibility testing and deletion. The graph may have
loops and parallel edges. No spanning-tree axiom is required. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

def eraseEdge (F : I.Edges) (e : Fin I.m) : I.Edges := fun d => F d && !(d == e)

def privateCut (F : I.Edges) (e : Fin I.m) (S : I.Cut) : Prop :=
  I.f S = true ∧ I.crosses e S ∧ ∀ d, F d = true → I.crosses d S → d = e

def minimal (F : I.Edges) : Prop :=
  I.feasible F ∧ ∀ e, F e = true → ∃ S, I.privateCut F e S

theorem private_iff {F : I.Edges} {e : Fin I.m} (hf : I.feasible F) :
    ¬ I.feasible (I.eraseEdge F e) ↔ ∃ S, I.privateCut F e S := by
  constructor
  · intro hn
    have witness : ∃ S, I.f S = true ∧ I.misses (I.eraseEdge F e) S := by
      apply Classical.byContradiction
      intro hno
      apply hn
      rw [I.feasible_cuts]
      intro S hS
      cases he : I.f S with
      | false => rfl
      | true => exact False.elim (hno ⟨S,he,hS⟩)
    obtain ⟨S,hs,hm⟩ := witness
    have unique : ∀ d, F d = true → I.crosses d S → d = e := by
      intro d hd hc
      by_cases he : d = e
      · exact he
      · exact False.elim (hc (hm d (by simp [eraseEdge,hd,he])))
    obtain ⟨d,hd,hc⟩ := hf S hs
    have := unique d hd hc
    subst d
    exact ⟨S,hs,hc,unique⟩
  · rintro ⟨S,hs,_,hu⟩ h
    obtain ⟨d,hd,hc⟩ := h S hs
    simp [eraseEdge] at hd
    exact hd.2 (hu d hd.1 hc)

theorem private_mono {F H : I.Edges} {e : Fin I.m} {S : I.Cut}
    (hsub : sub H F) (h : I.privateCut F e S) : I.privateCut H e S :=
  ⟨h.1,h.2.1,fun d hd => h.2.2 d (hsub d hd)⟩

def prune : List (Fin I.m) → I.Edges → I.Edges
  | [], F => F
  | e :: es, F =>
    let H := I.eraseEdge F e
    prune es (if I.test H then H else F)

theorem prune_spec (es : List (Fin I.m)) (F : I.Edges) (hf : I.feasible F) :
    sub (I.prune es F) F ∧ I.feasible (I.prune es F) ∧
    ∀ e ∈ es, I.prune es F e = true → ∃ S, I.privateCut (I.prune es F) e S := by
  induction es generalizing F with
  | nil => exact ⟨sub_refl _,hf,by simp⟩
  | cons e es ih =>
    rw [prune]
    split
    next ht =>
      have sube : sub (I.eraseEdge F e) F := by
        intro d hd
        simp [eraseEdge] at hd
        exact hd.1
      obtain ⟨hh,he,hp⟩ := ih _ ((I.test_spec _).mp ht)
      refine ⟨sub_trans hh sube,he,?_⟩
      intro d hd hd'
      rcases List.mem_cons.mp hd with h | h
      · subst d
        have := hh e hd'
        simp [eraseEdge] at this
      · exact hp d h hd'
    next ht =>
      obtain ⟨hh,he,hp⟩ := ih F hf
      refine ⟨hh,he,?_⟩
      intro d hd hd'
      rcases List.mem_cons.mp hd with h | h
      · subst d
        have hn : ¬ I.feasible (I.eraseEdge F e) := fun h => ht ((I.test_spec _).mpr h)
        obtain ⟨S,hS⟩ := (I.private_iff hf).mp hn
        exact ⟨S,I.private_mono hh hS⟩
      · exact hp d h hd'

def thin (F : I.Edges) := I.prune (List.finRange I.m) F

theorem thin_spec {F : I.Edges} (h : I.feasible F) :
    sub (I.thin F) F ∧ I.minimal (I.thin F) ∧ I.cost (I.thin F) ≤ I.cost F := by
  obtain ⟨hh,he,hp⟩ := I.prune_spec (List.finRange I.m) _ h
  exact ⟨hh,⟨he,fun e => hp e (mem_all e)⟩,I.cost_mono hh⟩

theorem minimal_forest {F : I.Edges} (h : I.minimal F) : I.acyclic F := by
  intro e he
  obtain ⟨S,hs⟩ := h.2 e he
  exact ⟨S,hs.2⟩

def forestOf (F : I.Edges) (hf : I.feasible F) : I.Forest :=
  ⟨I.thin F,(I.thin_spec hf).2.1.1,I.minimal_forest (I.thin_spec hf).2.1⟩

theorem forestOf_cost {F : I.Edges} (hf : I.feasible F) :
    (I.forestOf F hf).value ≤ I.cost F := (I.thin_spec hf).2.2

def checked (F : I.Edges) : Option I.Forest :=
  if h : I.test F = true then some (I.forestOf F ((I.test_spec F).mp h)) else none

theorem checked_iff (F : I.Edges) : I.checked F = none ↔ ¬ I.feasible F := by
  unfold checked
  rw [← I.test_spec]
  split <;> simp_all

theorem checked_cost {F : I.Edges} {H : I.Forest} (h : I.checked F = some H) :
    H.value ≤ I.cost F := by
  unfold checked at h
  split at h
  next ht =>
    cases h
    exact I.forestOf_cost ((I.test_spec F).mp ht)
  next => contradiction

/-- A leaf of a minimal solution on a quotient must be active. -/
theorem minimal_leaf {F : I.Edges} (hf : I.minimal F) {v : Fin I.n}
    {e : Fin I.m} (he : F e = true) (hv : I.crosses e (Proper.singleton v))
    (honly : ∀ d, F d = true → I.crosses d (Proper.singleton v) → d = e) :
    I.f (Proper.singleton v) = true := by
  obtain ⟨S,hS,hc,hunique⟩ := hf.2 e he
  cases hz : I.f (Proper.singleton v) with
  | true => rfl
  | false =>
    let T : I.Cut := fun x => xor (S x) (Proper.singleton v x)
    have ht : I.f T = true := by
      have tc : I.f T = I.f S := by
        apply I.proper.trace_congr
        intro x hx
        have hne : x ≠ v := by
          intro eq
          subst x
          change I.f (Proper.singleton v) = true at hx
          grind
        have h₀ : (x == v) = false := by simp [hne]
        simp [T,Proper.singleton,h₀]
      exact tc.trans hS
    obtain ⟨d,hd,hdc⟩ := hf.1 T ht
    by_cases eq : d = e
    · subst d
      apply False.elim
      apply hdc
      unfold crosses at hc hv
      unfold T
      revert hc hv
      cases S (I.left e) <;> cases S (I.right e) <;>
        cases Proper.singleton v (I.left e) <;> cases Proper.singleton v (I.right e) <;> simp
    · have h₁ : S (I.left d) = S (I.right d) :=
        Classical.byContradiction (fun h => eq (hunique d hd h))
      have h₂ : Proper.singleton v (I.left d) = Proper.singleton v (I.right d) :=
        Classical.byContradiction (fun h => eq (honly d hd h))
      exact False.elim (hdc (by unfold T; rw [h₁,h₂]))

end ConstrainedForest.Instance
