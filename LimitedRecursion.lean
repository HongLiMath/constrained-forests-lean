import ListAccess
/-! Cobham-style bounded iteration with a stored state. A bound is a unary counter computed before the iteration. -/
set_option autoImplicit false
namespace ConstrainedForest.PT
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

/-- A bound computed from the same input. It may depend on the input, including oracle answers. -/
def Limited (X : Scope) (b : X.dom → Nat) :=
  ∃ z, WI X z ∧ ∀ i, b i ≤ z i

namespace Limited
variable {m n : X.dom → Nat}
theorem of_read (h : WI X n) : Limited X n := ⟨n,h,fun _ => Nat.le_refl _⟩
theorem const (X : Scope) (k : Nat) : Limited X (fun _ => k) := of_read (.const _)
theorem mono (h : Limited X n) (he : ∀ i, m i ≤ n i) : Limited X m := by
  obtain ⟨z,hz,hu⟩ := h
  exact ⟨z,hz,fun i => Nat.le_trans (he i) (hu i)⟩
theorem pull (h : Limited X n) (f : Y ⟶ₚ X) : Limited Y (fun i => n (f i)) := by
  obtain ⟨z,hz,hu⟩ := h
  exact ⟨fun i => z (f i),hz.pull f,fun i => hu (f i)⟩
theorem add (h : Limited X m) (k : Limited X n) : Limited X (fun i => m i+n i) := by
  obtain ⟨a,ha,hh⟩ := h
  obtain ⟨b,hb,hk⟩ := k
  exact ⟨fun i => a i+b i,.two (a:=a) (b:=b) Two.nadd ha hb,fun i => Nat.add_le_add (hh i) (hk i)⟩
theorem mul (h : Limited X m) (k : Limited X n) : Limited X (fun i => m i*n i) := by
  obtain ⟨a,ha,hh⟩ := h
  obtain ⟨b,hb,hk⟩ := k
  exact ⟨fun i => a i*b i,.two (a:=a) (b:=b) Two.nmul ha hb,fun i => Nat.mul_le_mul (hh i) (hk i)⟩
theorem poly (h : Limited X n) (k : Nat) : Limited X (fun i => n i^k) := by
  induction k with
  | zero => simp; exact const X 1
  | succ k ih => simp only [Nat.pow_succ]; exact ih.mul h

theorem size (c : Codec K) {a : ∀ i, A i} (ha : Ok K a) :
    Limited X (fun i => (c.enc i (a i)).size) :=
  of_read (.one (a:=fun i => c.enc i (a i)) One.size (c.put ha))
end Limited

theorem Ok.iterate {n b : X.dom → Nat} (c : Codec K) (s : ∀ i, Nat → A i)
    (hn : WI X n) (hb : Limited X b) (hs : ∀ i j, j ≤ n i → (c.enc i (s i j)).size ≤ b i)
    (start : Ok K (fun i => s i 0))
    (step : ∀ {Y : Scope} (f : Y ⟶ₚ X) (j : Y.dom → Nat), WI Y j → (∀ i, j i < n (f i)) →
      Ok (K.pre f) (fun i => s (f i) (j i)) → Ok (K.pre f) (fun i => s (f i) (j i+1))) :
    Ok K (fun i => s i (n i)) := by
  obtain ⟨z,hz,hb'⟩ := hb
  apply c.unpack
  let t := fun i j => c.enc i (s i j)
  let p := fun i (j : Fin (n i)) => Word.node (.count j.val) (t i j.val)
  apply Read.loop t hn hz (fun i j hj => Nat.le_trans (hs i j hj) (hb' i)) (c.put start)
  let f := Map.forget (X:=X) p
  let j := fun i : (X.history n t).dom => i.2.val
  have hp := Read.extra (X:=X) p
  have hj : WI (X.history n t) j := Read.left (b:=fun i => t i.1 i.2.val) hp
  have hu : Read (X.history n t) (fun i => t i.1 i.2.val) := Read.right (a:=fun i => .count (j i)) hp
  exact (c.pre f).put (step f j hj (fun i => i.2.isLt)
    ((c.pre f).unpack (x:=fun i => s (f i) (j i)) hu))
end ConstrainedForest.PT
