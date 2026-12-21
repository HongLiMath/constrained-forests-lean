import Splitting
/-! Concatenation of recorded trails at an eliminated vertex. -/
set_option autoImplicit false
namespace ConstrainedForest.Off
variable {n m : Nat}
def Wire.value (f : Fin m → Rat) (p : Wire n m) := rs p.marks f

theorem Wire.rev_invol (p : Wire n m) : p.rev.rev = p := by
  simp [rev]

theorem Wire.rev_value (p : Wire n m) (f : Fin m → Rat) : Wire.value f p.rev = Wire.value f p :=
  perm_rs (List.reverse_perm p.marks) f

theorem Wire.oriented_value {p q : Wire n m} (ho : p.orients q) (f : Fin m → Rat) :
    Wire.value f q = Wire.value f p := by
  rcases ho with rfl | rfl
  · rfl
  · exact p.rev_value f

theorem Wire.join_value (p q : Wire n m) (f : Fin m → Rat) :
    Wire.value f (p.join q) = Wire.value f p + Wire.value f q := rs_append _ _ _

inductive Record (G : Net n m) (T : BSet (Node n)) : Wire n m → Prop
  | init {p : Wire n m} (hp : p ∈ G) : Record G T p
  | flip {p : Wire n m} (hp : Record G T p) : Record G T p.rev
  | splice {p q : Wire n m} (hp : Record G T p) (hq : Record G T q)
      (mid : p.dst = q.src) (out : T p.dst = false) : Record G T (p.join q)

theorem Record.reorient {G : Net n m} {T : BSet (Node n)}
    {p q : Wire n m} (h : Record G T q) (ho : p.orients q) : Record G T p := by
  rcases ho with rfl | rfl
  · exact h
  · exact p.rev_invol ▸ h.flip

structure Reduction (G H : Net n m) (T : BSet (Node n)) : Prop where
  costs : ∀ f, rs H (Wire.value f) = rs G (Wire.value f)
  smaller : H.length ≤ G.length
  below : ∀ X, size H X ≤ size G X
  keep : Preserves G H T
  traces : ∀ p ∈ H, Record G T p

variable {G H J : Net n m} {T : BSet (Node n)}
theorem Record.lift {p : Wire n m} (hr : Record H T p) (hs : Reduction G H T) :
    Record G T p := by
  induction hr with
  | init hp => exact hs.traces _ hp
  | flip _ ih => exact ih.flip
  | splice _ _ he ht i j => exact i.splice j he ht

theorem Reduction.id (G : Net n m) (T : BSet (Node n)) : Reduction G G T :=
  ⟨fun _ => rfl,Nat.le_refl _,fun _ => Rat.le_refl,
    fun _ _ _ _ X hx => ⟨X,hx,Rat.le_refl⟩,fun _ hp => .init hp⟩

theorem Reduction.trans (h : Reduction G H T) (k : Reduction H J T) : Reduction G J T := by
  refine ⟨fun f => (k.costs f).trans (h.costs f),Nat.le_trans k.smaller h.smaller,
    fun X => Rat.le_trans (k.below X) (h.below X),?_,fun p hp => (k.traces p hp).lift h⟩
  intro a b ha hb X hx
  obtain ⟨Y,hy,h1⟩ := k.keep a b ha hb X hx
  obtain ⟨Z,hz,h2⟩ := h.keep a b ha hb Y hy
  exact ⟨Z,hz,Rat.le_trans h2 h1⟩

theorem Admissible.reduction {x : Node n} {d : Pairing n m} (h : Admissible G x d)
    (hx : T x = false) : Reduction G d.next T := by
  obtain ⟨a,b,hp,ha,hb⟩ := h.edges
  refine ⟨?_,Nat.le_of_succ_le (Nat.le_of_eq h.shorter),?_,h.preserves hx,?_⟩
  · intro f
    unfold Pairing.next
    rw [perm_rs hp,rs_cons,rs_cons,rs_cons,Wire.oriented_value ha,Wire.oriented_value hb,
      Wire.join_value,Rat.add_assoc]
  · intro X
    have := h.difference X
    grind
  · intro p h1
    rcases List.mem_cons.mp h1 with rfl | ht
    · have hu : Record G T a := .init (hp.mem_iff.mpr (by simp))
      have hv : Record G T b := .init (hp.mem_iff.mpr (by simp))
      exact (hu.reorient ha).splice (hv.reorient hb) (h.center.1.trans h.center.2.symm)
        (h.center.1.symm ▸ hx)
    · exact .init (hp.mem_iff.mpr (by simp [ht]))

end ConstrainedForest.Off
