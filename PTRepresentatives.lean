import PTReorder
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Representative selection and weighted comparison, with an explicit Boolean test. -/
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

section
variable {α : Type}
def admitNext (r : α → α → Bool) (a : α) (ys : List α) :=
  if ys.any (r a) then ys else a :: ys

def selectClass [_inst : DecidableEq α] (r : α → α → Bool) (xs : List α) :=
  xs.foldr (admitNext r) []

theorem selectClass_bound (r : α → α → Bool) (xs : List α) :
    (xs.foldr (admitNext r) []).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons a xs ih =>
    rw [List.foldr_cons,admitNext]
    split
    · exact .cons a ih
    · exact .cons₂ a ih

theorem selectClass_spec [DecidableEq α] (r : α → α → Prop) [∀ x y, Decidable (r x y)] (xs : List α) :
    selectClass (fun x y => decide (r x y)) xs = reps r xs := by
  unfold selectClass
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.foldr_cons,admitNext,reps,ih]

def heaviest (r : α → α → Bool) (xs : List α) (w : α → Rat) (i : α) :=
  match argmin (fun j => -rs xs (fun x => ind (r x j) * w x)) xs with
  | none => false
  | some a => r i a

theorem heaviest_spec (r : α → α → Prop) [∀ x y, Decidable (r x y)] (xs : List α) (w : α → Rat)
    (i : α) : heaviest (fun x y => decide (r x y)) xs w i = Heaviest.chosen r xs w i := by
  unfold heaviest Heaviest.chosen Heaviest.winner Heaviest.around
  cases argmin (fun j => -rs xs (fun x => ind (decide (r x j)) * w x)) xs <;> rfl
end

pt_derive admitNext
pt_derive heaviest

theorem Rules.ConstrainedForest.PT.selectClass (X : Scope) (A : X.dom → Type) (K : Kind X A)
    (c : Codec K) (d : ∀ i, DecidableEq (A i))
    (r : ∀ i, A i → A i → Bool) (hr : Ok (K.arr (K.arr (kBool X))) r)
    (xs : ∀ i, List (A i)) (h : Ok K.seq xs) :
    Ok K.seq (fun i => @selectClass (A i) (d i) (r i) (xs i)) := by
  have hf : Ok (K.arr (K.seq.arr K.seq)) (fun i => _root_.ConstrainedForest.PT.admitNext (r i)) := by
    intro Y u a ha Z v s hs
    have hw : Ok (K.pre u) a := ha
    exact Rules.ConstrainedForest.PT.admitNext Z _ (K.pre (u ∘ₚ v)) (fun i => r (u (v i))) (hr.weaken (u ∘ₚ v))
      _ (hw.weaken v) _ hs
  exact Ok.rearrange (f:=fun i => _root_.ConstrainedForest.PT.admitNext (r i)) c h @hf
    (fun i s => (selectClass_bound (r i) s).length_le)
    (fun i s _ h => (selectClass_bound (r i) s).subset h)

open Instance.TrailSystem Kruskal Planar

theorem uniqTest {n : Nat} (xs : List (Mask n)) :
    selectClass (fun x y => decide (List.ofFn x = List.ofFn y)) xs = Near.uniq xs :=
  selectClass_spec Near.same xs

theorem groupsTest {I : Instance} (H : I.TrailSystem) (d : Table I.n) :
    selectClass (fun k j => decide (H.identified d k j)) (H.starts d) = H.groups d :=
  selectClass_spec (H.identified d) _

theorem pricesTest {I : Instance} (H : I.TrailSystem) (d : Table I.n) :
    selectClass (fun x y => decide (x=y))
      ((H.levelKeys d).map (fun k => H.rounded d (H.fee d k))) = H.prices d :=
  selectClass_spec Eq _

open FG
theorem colorsTest {α : Type} (V : List α) [DecidableEq α]
    (T S C : Graph α) (d : BSet α → Bool) (p : Edge α → Rat) :
    (C.filter fun i => heaviest (fun x y => decide (sameTone V T d x y))
      (Bundle.group (code V T S) C (code V T S i)) p i) = colorSet V T S C d p := by
  unfold colorSet
  apply congrArg (fun u => C.filter u)
  funext i
  exact heaviest_spec _ _ _ _

pt_via Near.uniq using uniqTest
end ConstrainedForest.PT
