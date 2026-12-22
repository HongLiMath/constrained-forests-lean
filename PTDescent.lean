import PTStack
import PTDensity
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! A recursion of bounded depth whose children have total mass at most the parent mass can be traversed with a stack of polynomial size. -/
namespace Descent
variable {α β : Type}
def grow (f : α → List α) (z : Nat × α) :=
  if z.1=0 then [] else (f z.2).map fun y => (z.1-1,y)
def showAt (g : α → List β) (z : Nat × α) :=
  if z.1=0 then [] else g z.2

pt_derive grow
pt_derive showAt

def charge (w : α → Nat) (z : Nat × α) := (z.1+1)*w z.2

theorem charge_down (w : α → Nat) (f : α → List α) (hp : ∀ x, 0 < w x)
    (hl : ∀ x, ((f x).map w).sum ≤ w x) :
    Stack.Decreases (grow f) (charge w) := by
  rintro ⟨k,x⟩
  cases k with
  | zero => simpa [Stack.load,grow,charge] using hp x
  | succ k =>
    have he : ∀ s : List α,
        Stack.load (charge w) (s.map fun y => (k,y)) = (k+1)*(s.map w).sum := by
      intro s
      induction s with
      | nil => simp [Stack.load]
      | cons a s ih =>
        change (k+1)*w a + Stack.load (charge w) (s.map fun y => (k,y)) = _
        rw [ih,List.map_cons,List.sum_cons,Nat.mul_add]
    have hg : grow f (k+1,x) = (f x).map fun y => (k,y) := by simp [grow]
    rw [hg,he]
    change _ < (k+1+1)*w x
    rw [Nat.succ_mul (k+1)]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (hl x)) (Nat.lt_add_of_pos_right (hp x))

theorem cost {X : Scope} {A B : X.dom → Type} {K : Kind X A} {L : Kind X B}
    {f : ∀ i, A i → List (A i)} {g : ∀ i, A i → List (B i)}
    {s : ∀ i, A i} {k : X.dom → Nat}
    (w : ∀ i, A i → Nat) (h0 : ∀ i x, 0 < w i x)
    (hl : ∀ i x, ((f i x).map (w i)).sum ≤ w i x)
    (u : ∀ i, Nat → A i → List (B i)) (hz : ∀ i x, u i 0 x=[])
    (he : ∀ i j x, u i (j+1) x=g i x ++ (f i x).flatMap (u i j))
    (hf : Ok (K.arr K.seq) f) (hg : Ok (K.arr L.seq) g)
    (hs : Ok K s) (hk : WI X k) (hw : WI X (fun i => w i (s i)))
    (ha : ∀ b, Limited X b → FitsOn K (fun i x => w i x ≤ b i)) :
    Ok L.seq (fun i => u i (k i) (s i)) := by
  let R := (kNat X).pair K
  have hc : Ok (R.arr R.seq) (fun i => grow (f i)) := by
    intro Y r x hx
    exact Rules.ConstrainedForest.PT.Descent.grow Y _ (K.pre r)
      (fun i => f (r i)) (hf.weaken r) x hx
  have hv : Ok (R.arr L.seq) (fun i => showAt (g i)) := by
    intro Y r x hx
    exact Rules.ConstrainedForest.PT.Descent.showAt Y _ (K.pre r) _ (L.pre r)
      (fun i => g (r i)) (hg.weaken r) x hx
  let b := fun i => (k i+1)*w i (s i)
  have hb : WI X b :=
    Read.two (a:=fun i => k i+1) (b:=fun i => w i (s i)) Two.nmul
      (Read.one (a:=k) One.succ hk) hw
  have ht : FitsOn R (fun i x => charge (w i) x ≤ b i) := by
    have hu := Limited.of_read hb
    apply ((FitsOn.nat hu).pair (ha b hu)).weaken
    intro i x hx
    exact ⟨Nat.le_trans (Nat.le_succ _) (Nat.le_trans
      (Nat.le_mul_of_pos_right _ (h0 i x.2)) hx),Nat.le_trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hx⟩
  refine Stack.cost (children:=fun i => grow (f i)) (send:=fun i => showAt (g i))
    (fun i => charge (w i)) (fun i => charge_down _ _ (h0 i) (hl i))
    (fun i z => u i z.1 z.2) ?_ @hc @hv (Ok.mk (K:=kNat X) hk hs) hb
    (fun _ => Nat.le_refl _) ht
  rintro i ⟨j,x⟩
  cases j with
  | zero => simp [hz,showAt,grow]
  | succ j =>
    simpa [showAt,grow,List.flatMap_map,Function.comp_def] using he i j x
end Descent
end ConstrainedForest.PT
