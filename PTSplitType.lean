import PTBoundedNear
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Uniformity of the external one-step splitting algorithm means applicability at every pair of readable dimensions. -/
open Off BSet
noncomputable abbrev kWire := Shape.ConstrainedForest.Off.Wire
noncomputable abbrev kPairing := Shape.ConstrainedForest.Off.Pairing
noncomputable abbrev kNet (X : Scope) (n m : X.dom → Nat) := (kWire X n m).seq
noncomputable abbrev kSplitAt (X : Scope) (n m : X.dom → Nat) :=
  (kNet X n m).arr ((kNode X n).arr (kPairing X n m))

def CanSplit (X : Scope) (s : X.dom → SplitOne) : Prop :=
  (∀ i, Mader (@s i)) ∧
  ∀ {Y : Scope} (f : Y ⟶ₚ X) (n m : Y.dom → Nat), WI Y n → WI Y m →
    Ok (kSplitAt Y n m) (fun i => @s (f i) (n i) (m i))

noncomputable def Shape.ConstrainedForest.Off.SplitOne (X : Scope) :
    Kind X (fun _ => _root_.ConstrainedForest.Off.SplitOne) where
  atMap {Y} _ s := CanSplit Y s
  pull _ g _ h := ⟨fun i => h.1 (g i),fun r => h.2 (g ∘ₚ r)⟩
  vac _ s h := by
    refine ⟨fun i => False.elim (h i),?_⟩
    intro Y f n m _ _ Z g a ha
    exact (Ok.vac (kSplitAt Y n m) (fun i => @s (f i) (n i) (m i))
      (fun i => h (f i))) g a ha
  glue {Y} _ s b hb h := by
    refine ⟨fun i => (h (b i)).1 ⟨i,rfl⟩,?_⟩
    intro Z r n m hn hm
    apply Ok.cases (hb.pull r)
    intro t
    let e := cond (X:=Z) (fun i => b (r i)) t
    let u := (r ∘ₚ e).into (p:=fun i => b i=t) (fun i => i.property)
    intro W v q hq
    exact (h t).2 u _ _ (hn.pull e) (hm.pull e) v q hq

noncomputable abbrev kSplit := Shape.ConstrainedForest.Off.SplitOne

namespace Cable
variable {n m : Nat}
def advance (s : Net n m → Node n → Pairing n m) (T : BSet (Node n)) (G : Net n m) :=
  (loose T G).elim G fun x => (s G x).next
def mass (G : Net n m) := (G.map (fun e => e.marks.length)).sum
pt_derive advance
pt_derive mass

theorem count (G : Net n m) : (mass G:Rat) = rs G (Wire.value (fun _ => 1)) := by
  rw [mass,cast_sum_nat]
  apply rs_congr
  intro e _
  simp only [Wire.value,rs_const,Rat.mul_one]

theorem transfer {T : BSet (Node n)} {G H : Net n m} (h : Reduction G H T) :
    mass H = mass G := by
  have he := h.costs (fun _ => 1)
  rw [← count,← count] at he
  exact_mod_cast he

theorem bound {s : SplitOne} (hm : Mader s) (T : BSet (Node n)) (G : Net n m) (he : Euler G)
    (j : Nat) :
    let H := Trace.state (advance s T) G j
    Euler H ∧ H.length ≤ G.length ∧ mass H = mass G := by
  induction j with
  | zero => exact ⟨he,Nat.le_refl _,rfl⟩
  | succ j ih =>
    let H := Trace.state (advance s T) G j
    obtain ⟨hu,hv,hw⟩ := ih
    rw [Trace.state]
    dsimp only [advance]
    cases e : loose T H with
    | none =>
      exact ⟨hu,hv,hw⟩
    | some x =>
      obtain ⟨hx,ht⟩ := (loose_prop T H).2 x e
      have hd := hm H x hu hx
      have hg := hd.reduction ht
      exact ⟨hd.even hu,Nat.le_trans hg.smaller hv,(transfer hg).trans hw⟩

theorem eq_iter (s : SplitOne) (T : BSet (Node n)) (G : Net n m) (k : Nat) :
    Trace.state (advance s T) G k = Off.iterate s T k G := by
  induction k generalizing G with
  | zero => rfl
  | succ k ih =>
    rw [Trace.tail,Off.iterate]
    cases e : loose T G with
    | none =>
      have ha : advance s T G = G := by simp [advance,e]
      exact (Trace.tail _ G k).symm.trans (Trace.stop (next:=advance s T)
        (send:=fun _ => ([] : List Nat)) ha rfl (k+1)).2
    | some x =>
      rw [show advance s T G=(s G x).next by simp [advance,e]]
      exact ih _
end Cable
end ConstrainedForest.PT
