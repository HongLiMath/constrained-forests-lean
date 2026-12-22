import PTFolds
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Polynomial storage relative to an invariant. A single codec must work across the entire input family. -/
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

def FitsOn (K : Kind X A) (P : ∀ i, A i → Prop) : Prop :=
  ∃ c : Codec K, ∃ b, Limited X b ∧ ∀ i x, P i x → (c.enc i x).size ≤ b i

theorem Fits.on (h : Fits K) : FitsOn K (fun _ _ => True) := by
  obtain ⟨c,b,hb,hl⟩ := h
  exact ⟨c,b,hb,fun i x _ => hl i x⟩

namespace FitsOn
variable {P Q : ∀ i, A i → Prop} {R : ∀ i, B i → Prop} {n : X.dom → Nat}

theorem weaken (h : FitsOn K P) (he : ∀ i x, Q i x → P i x) : FitsOn K Q := by
  obtain ⟨c,m,hm,hl⟩ := h
  exact ⟨c,m,hm,fun i x hx => hl i x (he i x hx)⟩

theorem mem (c : Codec K) {s : ∀ i, List (A i)} (h : Ok K.seq s) :
    FitsOn K (fun i x => x ∈ s i) :=
  ⟨c,_,Limited.size c.seq h,fun i _ hx => le_arr (c.enc i) hx⟩

theorem nat (h : Limited X n) : FitsOn (kNat X) (fun i x => x ≤ n i) :=
  ⟨Codec.nat X,_,h.add (.const X 1),fun _ _ hx => Nat.succ_le_succ hx⟩

theorem pre (h : FitsOn K P) (f : Y ⟶ₚ X) : FitsOn (K.pre f) (fun i => P (f i)) := by
  obtain ⟨c,m,hm,hl⟩ := h
  exact ⟨c.pre f,_,hm.pull f,fun i => hl (f i)⟩

theorem pair (h : FitsOn K P) (g : FitsOn L R) :
    FitsOn (K.pair L) (fun i x => P i x.1 ∧ R i x.2) := by
  obtain ⟨c,b,hb,hl⟩ := h
  obtain ⟨d,r,hr,hk⟩ := g
  exact ⟨c.pair d,_,(hb.add hr).add (.const X 1),
    fun i x hx => Nat.add_le_add_right (Nat.add_le_add (hl i x.1 hx.1) (hk i x.2 hx.2)) _⟩

theorem field (h : FitsOn K P) (p : ∀ i, B i → A i)
    (hi : ∀ i x y, p i x=p i y → x=y) :
    FitsOn (K.field p) (fun i x => P i (p i x)) := by
  obtain ⟨c,b,hb,hl⟩ := h
  exact ⟨c.through p hi,_,hb,fun i x => hl i (p i x)⟩

theorem seq (h : FitsOn K P) (hn : Limited X n) :
    FitsOn K.seq (fun i s => s.length ≤ n i ∧ ∀ x ∈ s, P i x) := by
  obtain ⟨c,b,hb,hl⟩ := h
  refine ⟨c.seq,_,(hn.mul (hb.add (.const X 1))).add (.const X 1),?_⟩
  intro i s hs
  exact Nat.le_trans (arr_le (c.enc i) s (b i) (fun v hv => hl i v (hs.2 v hv)))
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs.1) _)

theorem fn (h : FitsOn K P) (hn : WI X n) :
    FitsOn ((kFin X n).arr K) (fun i f => ∀ j, P i (f j)) := by
  obtain ⟨c,b,hb,hl⟩ := h
  refine ⟨c.fn hn,_,((Limited.of_read hn).mul (hb.add (.const X 1))).add (.const X 1),?_⟩
  intro i a ha
  have h' := arr_le (c.enc i) (List.ofFn a) (b i) (by
    intro v hv
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    exact hl i _ (ha j))
  rw [List.length_ofFn] at h'
  exact h'

theorem opt (h : FitsOn K P) :
    FitsOn K.opt (fun i y => ∀ x, y=some x → P i x) := by
  obtain ⟨c,b,hb,hl⟩ := h
  refine ⟨c.opt,_,hb.add (.const X 4),?_⟩
  intro i y hy
  cases y with
  | none =>
    change 4 ≤ b i+4
    omega
  | some x =>
    have hh := hl i x (hy _ rfl)
    change 2+(c.enc i x).size+1 ≤ b i+4
    omega

theorem iterate (h : FitsOn K P) (s : ∀ i, Nat → A i) (hn : WI X n)
    (hs : ∀ i j, j ≤ n i → P i (s i j)) (start : Ok K (fun i => s i 0))
    (step : ∀ {Y : Scope} (f : Y ⟶ₚ X) (j : Y.dom → Nat), WI Y j → (∀ i, j i < n (f i)) →
      Ok (K.pre f) (fun i => s (f i) (j i)) → Ok (K.pre f) (fun i => s (f i) (j i+1))) :
    Ok K (fun i => s i (n i)) := by
  obtain ⟨c,b,hb,hl⟩ := h
  exact Ok.iterate c s hn hb (fun i j hj => hl i _ (hs i j hj)) start @step
end FitsOn
end ConstrainedForest.PT
