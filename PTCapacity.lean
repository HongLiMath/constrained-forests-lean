import PTBranch
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! State sizes for dense Boolean matrices and other fixed-format data. -/
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}


theorem arr_le {α : Type} (f : α → Word) (xs : List α) (m : Nat)
    (h : ∀ x ∈ xs, (f x).size ≤ m) : (arr f xs).size ≤ xs.length*(m+1)+1 := by
  induction xs with
  | nil => simp [Word.size]
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [arr_cons,Word.size,List.length_cons,Nat.succ_mul]
    omega

theorem le_arr {α : Type} (f : α → Word) {x : α} {xs : List α} (h : x ∈ xs) :
    (f x).size ≤ (arr f xs).size := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [arr_cons,Word.size]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    have := ih h
    omega

def Fits (K : Kind X A) : Prop :=
  ∃ c : Codec K, ∃ b, Limited X b ∧ ∀ i x, (c.enc i x).size ≤ b i

namespace Fits
theorem bool (X : Scope) : Fits (kBool X) :=
  ⟨Codec.bool X,_,Limited.const X 2,fun _ _ => Nat.le_refl _⟩

theorem fin {n : X.dom → Nat} (h : WI X n) : Fits (kFin X n) :=
  ⟨Codec.fin X n,n,.of_read h,fun _ j => j.isLt⟩

theorem pre (h : Fits K) (f : Y ⟶ₚ X) : Fits (K.pre f) := by
  obtain ⟨c,b,hb,hl⟩ := h
  exact ⟨c.pre f,_,hb.pull f,fun i => hl (f i)⟩

theorem pair (h : Fits K) (g : Fits L) : Fits (K.pair L) := by
  obtain ⟨c,b,hb,hl⟩ := h
  obtain ⟨d,r,hr,hk⟩ := g
  exact ⟨c.pair d,_,(hb.add hr).add (.const X 1),
    fun i x => Nat.add_le_add_right (Nat.add_le_add (hl i x.1) (hk i x.2)) _⟩

theorem fn {n : X.dom → Nat} (h : Fits K) (hn : WI X n) : Fits ((kFin X n).arr K) := by
  obtain ⟨c,b,hb,hl⟩ := h
  refine ⟨c.fn hn,_,((Limited.of_read hn).mul (hb.add (.const X 1))).add (.const X 1),?_⟩
  intro i a
  have h' := arr_le (c.enc i) (List.ofFn a) (b i) (fun v _ => hl i v)
  rw [List.length_ofFn] at h'
  exact h'

theorem field (h : Fits K) (p : ∀ i, B i → A i)
    (hi : ∀ i x y, p i x=p i y → x=y) : Fits (K.field p) := by
  obtain ⟨c,b,hb,hl⟩ := h
  exact ⟨c.through p hi,_,hb,fun i x => hl i (p i x)⟩

theorem mask {n : X.dom → Nat} (hn : WI X n) : Fits (kMask X n) := (bool X).fn hn

theorem blocks {n : X.dom → Nat} (hn : WI X n) :
    Fits (Shape.ConstrainedForest.Blocks X (fun i => Fin (n i)) (kFin X n)) := by
  apply ((mask hn).fn hn).field (B:=fun i => Blocks (Fin (n i))) (fun _ => Blocks.cell)
  intro i x y h
  cases x
  cases y
  simp_all

theorem iterate {n : X.dom → Nat} (h : Fits K) (s : ∀ i, Nat → A i)
    (hn : WI X n) (start : Ok K (fun i => s i 0))
    (step : ∀ {Y : Scope} (f : Y ⟶ₚ X) (j : Y.dom → Nat), WI Y j → (∀ i, j i < n (f i)) →
      Ok (K.pre f) (fun i => s (f i) (j i)) → Ok (K.pre f) (fun i => s (f i) (j i+1))) :
    Ok K (fun i => s i (n i)) := by
  obtain ⟨c,b,hb,hl⟩ := h
  exact Ok.iterate c s hn hb (fun i j _ => hl i (s i j)) start @step
end Fits
end ConstrainedForest.PT
