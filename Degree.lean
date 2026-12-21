import ForestCount
/-! Reverse degree estimates, allowing both isolated active classes and
charged inactive leaves. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

def deg (F : I.Edges) (v : Fin I.n) := I.degree F (Proper.singleton v)
def activeDegree (F : I.Edges) (A : I.Cut) :=
  rs (List.finRange I.n) (fun v => ind (A v)*I.deg F v)

theorem deg_nonneg (F : I.Edges) (v : Fin I.n) : 0 ≤ I.deg F v :=
  rs_nonneg (fun _ _ => Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _))

theorem singleton_count (u : Fin I.n) :
    rs (List.finRange I.n) (fun v => ind (Proper.singleton v u)) = 1 := by
  rw [rs_one (a:=u)]
  · simp [Proper.singleton]
  · intro v hne
    have he : (u == v) = false := by simp [Ne.symm hne]
    simp [Proper.singleton,he]

theorem end_count (e : Fin I.m) :
    rs (List.finRange I.n) (fun v => ind (I.cutBit (Proper.singleton v) e)) ≤ 2 := by
  have h : rs (List.finRange I.n) (fun v => ind (I.cutBit (Proper.singleton v) e)) ≤
      rs (List.finRange I.n) (fun v =>
        ind (Proper.singleton v (I.left e))+ind (Proper.singleton v (I.right e))) := by
    apply rs_mono_fin
    intro v
    unfold cutBit
    cases Proper.singleton v (I.left e) <;> cases Proper.singleton v (I.right e) <;>
      simp <;> grind
  rw [rs_add,I.singleton_count,I.singleton_count] at h
  grind

theorem degree_sum (F : I.Edges) :
    rs (List.finRange I.n) (I.deg F) ≤ 2*mass F := by
  unfold deg degree mass
  rw [rs_swap (f:=fun v e => ind (F e)*ind (I.cutBit (Proper.singleton v) e)),← rs_smul]
  apply rs_mono_fin
  intro e
  rw [rs_smul,Rat.mul_comm 2]
  exact Rat.mul_le_mul_of_nonneg_left (I.end_count e) (ind_nonneg _)

theorem deg_used {F : I.Edges} {v : Fin I.n} (h : I.incident F v = true) :
    1 ≤ I.deg F v := by
  obtain ⟨e,he,hc⟩ := I.incident_iff.mp h
  have hn := rs_ge (f:=fun d => ind (F d)*ind (I.cutBit (Proper.singleton v) d))
    (xs:=List.finRange I.m) (fun _ _ => Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _))
      (mem_all e)
  dsimp only at hn
  rwa [he,(I.cutBit_iff _ _).mpr hc,ind_true,Rat.mul_one] at hn

theorem inactive_degree {F : I.Edges} (hf : I.minimal F)
    {v : Fin I.n} (h : I.incident F v = true) (hz : I.f (Proper.singleton v) = false) :
    2 ≤ I.deg F v := by
  obtain ⟨e,he,hc⟩ := I.incident_iff.mp h
  by_cases hp : ∃ d, F d = true ∧ I.crosses d (Proper.singleton v) ∧ e ≠ d
  · obtain ⟨d,hd,hk,hne⟩ := hp
    exact I.degree_ge_two he hd hne ((I.cutBit_iff _ _).mpr hc) ((I.cutBit_iff _ _).mpr hk)
  · have leaf := I.minimal_leaf hf he hc (by
      intro d hd hk
      exact Classical.byContradiction (fun hne => hp ⟨d,hd,hk,Ne.symm hne⟩))
    grind

theorem degree_ledger {F : I.Edges} (hf : I.minimal F)
    {A L : I.Cut} (h : ∀ v, I.f (Proper.singleton v) = true → A v = true ∨ L v = true)
    (v : Fin I.n) :
    ind (A v)*I.deg F v + 2*ind (I.incident F v) ≤ I.deg F v + 2*ind (A v)+ind (L v) := by
  have h0 := I.deg_nonneg F v
  have hl := ind_nonneg (L v)
  have hi := ind_le (I.incident F v)
  cases ha : A v with
  | true => rw [ind_true,Rat.one_mul]; grind
  | false =>
    rw [ind_false,Rat.zero_mul]
    cases hu : I.incident F v with
    | false => rw [ind_false]; grind
    | true =>
      rw [ind_true]
      cases he : L v with
      | true =>
        have h1 := I.deg_used hu
        rw [ind_true]
        grind
      | false =>
        have hz : I.f (Proper.singleton v) = false := by
          have := h v
          cases hv : I.f (Proper.singleton v) <;> grind
        have h2 := I.inactive_degree hf hu hz
        rw [ind_false]
        grind

theorem degree_bound {F : I.Edges} (hf : I.minimal F)
    {A L : I.Cut} (h : ∀ v, I.f (Proper.singleton v) = true → A v = true ∨ L v = true)
    {k : Rat} (count : mass F + k ≤ mass (I.incident F)) :
    I.activeDegree F A ≤ 2*mass A - 2*k + mass L := by
  have hh := rs_mono_fin (I.degree_ledger hf h)
  rw [rs_add,rs_smul,rs_add,rs_add,rs_smul] at hh
  have hd := I.degree_sum F
  change I.activeDegree F A + 2*mass (I.incident F) ≤
    rs (List.finRange I.n) (I.deg F)+2*mass A+mass L at hh
  grind

theorem degree_one {F : I.Edges} (hf : I.minimal F)
    {A L : I.Cut} (h : ∀ v, I.f (Proper.singleton v) = true → A v = true ∨ L v = true)
    (nonempty : ∃ v, I.f (Proper.singleton v) = true) :
    I.activeDegree F A ≤ 2*mass A - 2 + mass L := by
  obtain ⟨v,hv⟩ := nonempty
  have ht := I.minimal_forest hf
  have hc := I.forest_count ht (I.incident_support ht) ⟨v,I.active_incident hf.1 v hv⟩
  have he := I.degree_bound hf h hc
  rwa [Rat.mul_one] at he

theorem degree_many {F : I.Edges} (hf : I.minimal F)
    (A : I.Cut) (ha : ∀ v, I.f (Proper.singleton v) = true ↔ A v = true)
    (p : Fin I.n → Fin I.n) (no_cross : ∀ e, F e = true → p (I.left e) = p (I.right e))
    (O : I.Cut) (ho : ∀ v, O v = true → ∃ w, A w = true ∧ p w = v) :
    I.activeDegree F A ≤ 2*mass A - 2*mass O := by
  have ht := I.minimal_forest hf
  have hocc : ∀ v, O v = true → ∃ w, I.incident F w = true ∧ p w = v := by
    intro v hv
    obtain ⟨w,hw,hp⟩ := ho v hv
    exact ⟨w,I.active_incident hf.1 w ((ha w).mpr hw),hp⟩
  have hc := I.count_blocks ht (I.incident_support ht) p no_cross O hocc
  have he := I.degree_bound (A:=A) (L:=nil) hf (fun v h => .inl ((ha v).mp h)) hc
  rwa [mass_nil,Rat.add_zero] at he

theorem retro_degree {F : I.Edges} (hf : I.minimal F) {A : I.Cut}
    (h : ∀ v, I.f (Proper.singleton v) = true → A v = true)
    (ha : ∃ v, A v = true) : I.activeDegree F A ≤ 2*mass A - 2 := by
  by_cases he : ∃ v, I.incident F v = true
  · have ht := I.minimal_forest hf
    have count := I.forest_count ht (I.incident_support ht) he
    have hd := I.degree_bound (A:=A) (L:=nil) hf (fun v hv => .inl (h v hv)) count
    rwa [mass_nil,Rat.add_zero,Rat.mul_one] at hd
  · obtain ⟨v,hv⟩ := ha
    have h1 := mass_positive hv
    have h0 : I.activeDegree F A = 0 := by
      apply rs_eq_zero
      intro u _
      have hd : I.deg F u = 0 := by
        apply rs_eq_zero
        intro e _
        cases hx : F e with
        | false => simp
        | true => exact False.elim (he ⟨_,(I.incident_support (I.minimal_forest hf) e hx).1⟩)
      rw [hd,Rat.mul_zero]
    grind
end ConstrainedForest.Instance
