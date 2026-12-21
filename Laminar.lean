import GridRows
/-! Separating proper requirements with a rooted family of fundamental
cuts. The atom argument uses only laminarity and pair cut witnesses. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet
variable {α : Type}

def signature (xs : List (BSet α)) (u v : α) : Bool :=
  xs.all (fun S => S u == S v)

theorem signature_iff (xs : List (BSet α)) (u v : α) :
    signature xs u v = true ↔ ∀ S ∈ xs, S u = S v := by
  simp [signature,List.all_eq_true]

def atoms (xs : List (BSet α)) : Blocks α where
  cell := signature xs
  refl := by intro u; rw [signature_iff]; simp
  congr := by
    intro v w h
    rw [signature_iff] at h
    apply BSet.ext
    intro u
    rw [signature_iff,signature_iff]
    constructor
    · intro k S hs; rw [← h S hs,k S hs]
    · intro k S hs; rw [h S hs,k S hs]

def innerFirst (S T : BSet α) : Prop := sub S T ∨ disj S T

theorem split_zero {f : BSet α → Bool} (p : Proper f)
    {xs : List (BSet α)} (ordered : xs.Pairwise innerFirst)
    (zero : ∀ S ∈ xs, f S = false) (v : α) :
    f (signature xs v) = false := by
  induction xs with
  | nil =>
    have he : signature ([] : List (BSet α)) v = BSet.all := by funext u; simp [signature,all]
    rw [he,p.full]
  | cons A xs ih =>
    obtain ⟨hord,hxs⟩ := List.pairwise_cons.mp ordered
    have hz := zero A (by simp)
    have ho := ih hxs (fun S hs => zero S (by simp [hs]))
    have one : ∀ w, A w = true → sub A (signature xs w) := by
      intro w hw u hu
      rw [signature_iff]
      intro T ht
      rcases hord T ht with h | h
      · rw [h w hw,h u hu]
      · rw [h w hw,h u hu]
    have cell : ∀ u, signature (A::xs) v u = true ↔
        A v = A u ∧ signature xs v u = true := by
      intro u
      simp [signature]
    cases hv : A v with
    | true =>
      have he : signature (A::xs) v = A := by
        apply BSet.ext
        intro u
        rw [cell,hv]
        exact ⟨fun h => h.1.symm,fun ha => ⟨ha.symm,one v hv u ha⟩⟩
      rw [he,hz]
    | false =>
      have he : signature (A::xs) v = diff (signature xs v) A := by
        apply BSet.ext
        intro u
        rw [cell,hv]
        simp [diff,and_comm]
      rw [he]
      by_cases h : ∃ w, A w = true ∧ signature xs v w = true
      · obtain ⟨w,hw,hs⟩ := h
        have hc : signature xs v = signature xs w := (atoms xs).congr v w hs
        have hh : sub A (signature xs v) := by rw [hc]; exact one w hw
        rw [p.remove hz hh,ho]
      · have same : diff (signature xs v) A = signature xs v := by
          apply BSet.ext
          intro u
          simp [diff]
          intro hs
          cases hu : A u with
          | false => rfl
          | true => exact False.elim (h ⟨u,hu,hs⟩)
        rw [same,ho]

def laminar (xs : List (BSet α)) : Prop :=
  ∀ A ∈ xs, ∀ B ∈ xs, sub A B ∨ sub B A ∨ disj A B

variable {n : Nat}
def card (A : BSet (Fin n)) : Nat := ((List.finRange n).filter A).length

theorem card_sub {A B : BSet (Fin n)} (h : sub A B) : card A ≤ card B := by
  have hl := rs_mono_fin (fun i => ind_mono (h i))
  rw [rs_ind,rs_ind] at hl
  exact Rat.natCast_le_natCast.mp hl

theorem card_reverse {A B : BSet (Fin n)} (h : sub B A) (hle : card A ≤ card B) :
    sub A B := by
  intro v hv
  have h0 := Rat.natCast_le_natCast.mpr hle
  have h1 := rs_ge (xs:=List.finRange n) (f:=fun i => ind (A i)-ind (B i))
    (fun i _ => by have := ind_mono (h i); grind) (mem_all v)
  dsimp only at h1
  rw [hv,ind_true,rs_sub,rs_ind,rs_ind] at h1
  unfold card at h0
  cases hh : B v with
  | true => rfl
  | false => rw [hh,ind_false] at h1; grind

theorem order_atoms {xs : List (BSet (Fin n))} (h : laminar xs) :
    (xs.mergeSort (fun A B => decide (card A ≤ card B))).Pairwise innerFirst := by
  let cmp := fun A B : BSet (Fin n) => decide (card A ≤ card B)
  have ord := List.sorted_mergeSort (le:=cmp)
    (by intro a b c; simp [cmp]; omega) (by intro a b; simp [cmp]; omega) xs
  apply ord.imp_of_mem
  intro a b ha hb hab
  have hle : card a ≤ card b := of_decide_eq_true hab
  rcases h a (List.mem_mergeSort.mp ha) b (List.mem_mergeSort.mp hb) with h | h | h
  · exact .inl h
  · exact .inl (card_reverse h hle)
  · exact .inr h

theorem atoms_zero {f : BSet (Fin n) → Bool} (p : Proper f)
    {xs : List (BSet (Fin n))} (h : laminar xs) (hz : ∀ A ∈ xs, f A = false)
    (v : Fin n) : f ((atoms xs).cell v) = false := by
  let ys := xs.mergeSort (fun A B => decide (card A ≤ card B))
  have he : (atoms xs).cell v = signature ys v := by
    apply BSet.ext
    intro w
    change signature xs v w = true ↔ _
    rw [signature_iff,signature_iff]
    simp only [ys,List.mem_mergeSort]
  rw [he]
  exact split_zero p (order_atoms h) (fun S hs => hz S (List.mem_mergeSort.mp hs)) v

theorem atom_union_zero {f : BSet (Fin n) → Bool} (p : Proper f)
    {xs : List (BSet (Fin n))} (h : laminar xs) (hz : ∀ A ∈ xs, f A = false)
    {S : BSet (Fin n)} (seps : ∀ v w, S v ≠ S w → ∃ A ∈ xs, A v ≠ A w) :
    f S = false := by
  apply (atoms xs).zero_of_classes p (List.finRange n) S _ (fun v _ => mem_all v)
  · exact fun v _ => atoms_zero p h hz v
  · intro v w hvw
    apply Classical.byContradiction
    intro hn
    obtain ⟨A,ha,hne⟩ := seps v w hn
    exact hne ((signature_iff xs v w).mp hvw A ha)

end ConstrainedForest
