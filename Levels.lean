import CrossMass
/-! Summation by parts along a merge history. Equal successive
prices contribute zero to the excess term. -/
set_option autoImplicit false
namespace ConstrainedForest.Kruskal
variable {n : Nat}
def lastPrice : Rat → Log n → Rat
  | z,[] => z
  | _,q::qs => lastPrice q.p qs
def increments (U : Group n → Rat) (f : Rat → Rat) : Rat → Log n → Rat
  | _,[] => 0
  | z,q::qs => (f q.p - f z)*U q.B + increments U f q.p qs

def root (P : BSet (Fin n)) (d : Table n) := lastPrice 0 (run P d)
def mst (P : BSet (Fin n)) (d : Table n) := price (run P d)
def MonoOn (f : Rat → Rat) : Prop := ∀ x y, 0 ≤ x → x ≤ y → f x ≤ f y
theorem id_mono : MonoOn id := fun _ _ _ h => h

variable {P : BSet (Fin n)} {d : Table n} {B : Group n} {qs : Log n} {q : Merge n}
theorem Least.after (h : Least P d q) (ht : Chain P d q.next qs) :
    ∀ p ∈ qs, q.p ≤ p.p := by
  apply ht.lower
  intro a b ha hb hd
  apply h.min _ _ ha hb
  cases hx : q.B.cell a b with
  | false => rfl
  | true =>
    have hh : q.next.cell a b = true := q.B.refines_join _ _ _ _ hx
    rw [hd] at hh
    contradiction

theorem Chain.telescope (h : Chain P d B qs) (U : Group n → Rat) (f : Rat → Rat)
    (z w : Rat) (he : ∀ D, One P D → U D = w) :
    rs qs (fun p => f p.p*(U p.B-U p.next)) =
    increments U f z qs + f z*U B - f (lastPrice z qs)*w := by
  induction h generalizing z with
  | @stop C hc =>
    rw [rs_nil,increments,lastPrice,he C hc]
    grind
  | @step p ps _ _ ih =>
    rw [rs_cons,increments,lastPrice,ih p.p]
    grind

theorem Chain.increments_nonneg (h : Chain P d B qs) {U : Group n → Rat} {f : Rat → Rat}
    (hu : ∀ p, Least P d p → 0 ≤ U p.B) (hf : MonoOn f) {z : Rat} (hz : 0 ≤ z)
    (hz' : ∀ p ∈ qs, z ≤ p.p) : 0 ≤ increments U f z qs := by
  induction h generalizing z with
  | stop => exact Rat.le_refl
  | @step p ps hp ht ih =>
    have hk := hz' p List.mem_cons_self
    have h0 := hf _ _ hz hk
    have h1 := Rat.mul_nonneg (show 0 ≤ f p.p - f z by grind) (hu _ hp)
    have h2 := ih (Rat.le_trans hz hk) (hp.after ht)
    rw [increments]
    grind

theorem last_le {z r : Rat} (hz : z ≤ r) (h : ∀ p ∈ qs, p.p ≤ r) :
    lastPrice z qs ≤ r := by
  induction qs generalizing z with
  | nil => exact hz
  | cons p ps ih => exact ih (h p List.mem_cons_self) (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem Chain.last_ge (h : Chain P d B qs) {z : Rat} (hz : ∀ p ∈ qs, z ≤ p.p) :
    z ≤ lastPrice z qs ∧ ∀ p ∈ qs, p.p ≤ lastPrice z qs := by
  induction h generalizing z with
  | stop => exact ⟨Rat.le_refl,by simp⟩
  | @step p ps hp ht ih =>
    have h1 := hz p List.mem_cons_self
    obtain ⟨h2,h3⟩ := ih (hp.after ht)
    refine ⟨Rat.le_trans h1 h2,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h2
    · exact h3 q hq

theorem fee_nonneg (hn : Nonneg P d) : ∀ p ∈ run P d, 0 ≤ p.p :=
  (run_spec _ _).lower (fun x y hx hy _ => hn x y hx hy)
theorem root_bounds (hn : Nonneg P d) :
    0 ≤ root P d ∧ ∀ p ∈ run P d, p.p ≤ root P d :=
  (run_spec P d).last_ge (fee_nonneg hn)
theorem mst_nn (hn : Nonneg P d) : 0 ≤ mst P d := rs_nonneg (fee_nonneg hn)
theorem bott_root (hn : Nonneg P d) {a b : Fin n} (ha : P a = true) (hb : P b = true) :
    bott P d a b ≤ root P d := by
  rw [bott_eq]
  cases he : (start n).cell a b with
  | true => rw [(run_spec P d).first_zero he]; exact (root_bounds hn).1
  | false =>
    obtain ⟨q,hq,he',_⟩ := (run_spec P d).attains ha hb he
    rw [he']
    exact (root_bounds hn).2 q hq

theorem root_by_cuts {r : Rat} (hr : 0 ≤ r)
    (h : ∀ X : BSet (Fin n), (∃ a, P a = true ∧ X a = true) →
      (∃ b, P b = true ∧ X b = false) →
      ∃ a b, P a = true ∧ P b = true ∧ X a = true ∧ X b = false ∧ d a b ≤ r) :
    root P d ≤ r := by
  apply last_le hr
  intro p hp
  have he := (run_spec P d).valid _ hp
  obtain ⟨a,b,ha,hb,hx,hy,hd⟩ := h (p.B.cell p.a)
    ⟨_,he.left,p.B.refl p.a⟩ ⟨_,he.right,he.fresh⟩
  apply Rat.le_trans _ hd
  apply he.min _ _ ha hb
  rw [← p.B.congr _ _ hx]
  exact hy
end ConstrainedForest.Kruskal
