import Counting
/-! The degree deficit of a forest, including a separate unit for every
occupied component of a specified coarser partition. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

def supported (F : I.Edges) (U : I.Cut) : Prop :=
  ∀ e, F e = true → U (I.left e) = true ∧ U (I.right e) = true

theorem acyclic_sub {F H : I.Edges} (h : sub H F) (hf : I.acyclic F) : I.acyclic H := by
  intro e he
  obtain ⟨S,hc,hp⟩ := hf e (h e he)
  exact ⟨S,hc,fun d hd => hp d (h d hd)⟩

theorem bridge_oriented {F : I.Edges} (hf : I.acyclic F)
    {e : Fin I.m} (he : F e = true) :
    ∃ T, T (I.left e) = true ∧ T (I.right e) = false ∧ I.misses (I.eraseEdge F e) T := by
  obtain ⟨S,hse,hp⟩ := hf e he
  have hm : I.misses (I.eraseEdge F e) S := by
    intro d hd
    simp [eraseEdge] at hd
    exact Classical.byContradiction (fun h => hd.2 (hp d hd.1 h))
  unfold crosses at hse
  cases hl : S (I.left e) with
  | true => exact ⟨S,hl,by grind,hm⟩
  | false =>
    have hr : S (I.right e) = true := by grind
    exact ⟨compl S,by simp [compl,hl],by simp [compl,hr],
      fun d hd => congrArg Bool.not (hm d hd)⟩

theorem erase_mass {F : I.Edges} {e : Fin I.m} (he : F e = true) :
    mass F = mass (I.eraseEdge F e)+1 := by
  have hs : disj (I.eraseEdge F e) (Proper.singleton e) := by
    intro d hd
    simp [eraseEdge] at hd
    simp [Proper.singleton,hd.2]
  have h : F = cup (I.eraseEdge F e) (Proper.singleton e) := by
    funext d
    by_cases hd : d = e
    · subst d; simp [cup,eraseEdge,Proper.singleton,he]
    · have h₀ : (d == e) = false := by simp [hd]
      simp [cup,eraseEdge,Proper.singleton,h₀]
  have hh := mass_add hs
  rw [← h,mass_point] at hh
  exact hh

theorem forest_induction (k : Nat) (F : I.Edges) (U : I.Cut) (hf : I.acyclic F)
    (hu : I.supported F U) (hn : ∃ v, U v = true) (hk : card F < k) :
    mass F + 1 ≤ mass U := by
  induction k generalizing F U with
  | zero => omega
  | succ k ih =>
    by_cases ne : ∃ e, F e = true
    · obtain ⟨e,he⟩ := ne
      obtain ⟨T,hl,hr,hm⟩ := I.bridge_oriented hf he
      let S := fun d => T (I.left d)
      let F₀ := I.eraseEdge F e
      have hsub : sub F₀ F := by
        intro d hd
        exact (Bool.and_eq_true _ _ |>.mp hd).1
      have small : card F₀ < k := by
        have hlt := card_strict hsub he (by simp [F₀,eraseEdge])
        omega
      have hlsub : sub (cap F₀ S) F₀ := by
        intro d hd; exact (Bool.and_eq_true _ _ |>.mp hd).1
      have hrsub : sub (diff F₀ S) F₀ := by
        intro d hd; exact (Bool.and_eq_true _ _ |>.mp hd).1
      have hlive : ∃ v, cap U T v = true :=
        ⟨I.left e,by simp [cap,hl,(hu e he).1]⟩
      have hrive : ∃ v, diff U T v = true :=
        ⟨I.right e,by simp [diff,hr,(hu e he).2]⟩
      have hfl : I.supported (cap F₀ S) (cap U T) := by
        intro d hd
        have hd₀ := hlsub d hd
        obtain ⟨ha,hb⟩ := hu d (hsub d hd₀)
        have hd₁ : T (I.left d) = true := (Bool.and_eq_true _ _ |>.mp hd).2
        have hd₂ : T (I.right d) = true := (hm d hd₀).symm.trans hd₁
        simp [cap,ha,hb,hd₁,hd₂]
      have hfr : I.supported (diff F₀ S) (diff U T) := by
        intro d hd
        have hd₀ := hrsub d hd
        obtain ⟨ha,hb⟩ := hu d (hsub d hd₀)
        have hd₁ : T (I.left d) = false := by
          simp only [diff,S,Bool.and_eq_true,Bool.not_eq_true'] at hd
          exact hd.2
        have hd₂ : T (I.right d) = false := (hm d hd₀).symm.trans hd₁
        simp [diff,ha,hb,hd₁,hd₂]
      have ha := ih _ _ (I.acyclic_sub (sub_trans hlsub hsub) hf) hfl hlive
        (Nat.lt_of_le_of_lt (card_sub hlsub) small)
      have hb := ih _ _ (I.acyclic_sub (sub_trans hrsub hsub) hf) hfr hrive
        (Nat.lt_of_le_of_lt (card_sub hrsub) small)
      have hm' : mass F = mass F₀+1 := I.erase_mass he
      rw [hm',mass_split F₀ S,mass_split U T]
      grind
    · obtain ⟨v,hv⟩ := hn
      rw [mass_zero_of_empty ne,Rat.zero_add]
      exact mass_positive hv

theorem forest_count {F : I.Edges} {U : I.Cut} (hf : I.acyclic F)
    (hu : I.supported F U) (hn : ∃ v, U v = true) : mass F + 1 ≤ mass U :=
  I.forest_induction (card F+1) F U hf hu hn (Nat.lt_succ_self _)

def incident (F : I.Edges) (v : Fin I.n) : Bool :=
  (List.finRange I.m).any (fun e => F e && I.cutBit (Proper.singleton v) e)

theorem incident_iff {F : I.Edges} {v : Fin I.n} :
    I.incident F v = true ↔ ∃ e, F e = true ∧ I.crosses e (Proper.singleton v) := by
  simp [incident,List.any_eq_true,mem_all]

theorem incident_support {F : I.Edges} (hf : I.acyclic F) :
    I.supported F (I.incident F) := by
  intro e he
  obtain ⟨S,hc,_⟩ := hf e he
  have hne : I.left e ≠ I.right e := by intro eq; apply hc; rw [eq]
  constructor
  · exact I.incident_iff.mpr ⟨e,he,by simp [crosses,Proper.singleton,Ne.symm hne]⟩
  · exact I.incident_iff.mpr ⟨e,he,by simp [crosses,Proper.singleton,hne]⟩

theorem active_incident {F : I.Edges} (hf : I.feasible F)
    (v : Fin I.n) (ht : Proper.terminal I.f v = true) : I.incident F v = true :=
  I.incident_iff.mpr (hf (Proper.singleton v) ht)

theorem count_blocks {F : I.Edges} {U : I.Cut} (hf : I.acyclic F)
    (hu : I.supported F U) (p : Fin I.n → Fin I.n)
    (no_cross : ∀ e, F e = true → p (I.left e) = p (I.right e))
    (occupied : I.Cut) (ho : ∀ v, occupied v = true → ∃ w, U w = true ∧ p w = v) :
    mass F + mass occupied ≤ mass U := by
  let E := fun v e => F e && decide (p (I.left e) = v)
  let V := fun v w => U w && decide (p w = v)
  have piece : ∀ v, mass (E v)+ind (occupied v) ≤ mass (V v) := by
    intro v
    have sube : sub (E v) F := fun e he => (Bool.and_eq_true _ _ |>.mp he).1
    have support : I.supported (E v) (V v) := by
      intro e he
      have h := sube e he
      have he' : p (I.left e) = v := by simp [E] at he; exact he.2
      obtain ⟨hl,hr⟩ := hu e h
      simp [V,hl,hr,← no_cross e h,he']
    by_cases hv : ∃ w, V v w = true
    · have h1 := I.forest_count (I.acyclic_sub sube hf) support hv
      have h2 := ind_le (occupied v)
      grind
    · have hocc : occupied v = false := by
        cases he : occupied v with
        | false => rfl
        | true =>
          obtain ⟨w,hw,hp⟩ := ho v he
          exact False.elim (hv ⟨w,by simp [V,hw,hp]⟩)
      have hempty : ¬∃ e, E v e = true := by
        rintro ⟨e,he⟩; exact hv ⟨_,(support e he).1⟩
      rw [mass_zero_of_empty hempty,hocc,ind_false,Rat.add_zero]
      exact mass_nonneg _
  have fiber : ∀ {m : Nat} (q : Fin m → Fin I.n) (G : BSet (Fin m)),
      rs (List.finRange I.n) (fun v => mass (fun e => G e && decide (q e = v))) = mass G := by
    intro m q G
    apply Eq.trans _ (count_fibers q (fun e => ind (G e)))
    apply rs_congr
    intro v _
    apply rs_congr
    intro e _
    by_cases h : q e = v <;> simp [h]
  have h := rs_mono_fin piece
  rw [rs_add] at h
  have h1 : rs (List.finRange I.n) (fun v => mass (E v)) = mass F :=
    fiber (fun e => p (I.left e)) F
  have h2 : rs (List.finRange I.n) (fun v => mass (V v)) = mass U := fiber p U
  rw [h1,h2] at h
  exact h
end ConstrainedForest.Instance
