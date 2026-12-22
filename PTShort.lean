import PTColor
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Cover pruning and stable partitions. Every saved list entry comes from an original list. -/
open ShortCover
namespace Prune
variable {α β : Type} (Q : List β) (p : β → α → Bool)
abbrev State (α : Type) := List α × List α
def step (s : State α) : State α :=
  match s.2 with
  | [] => s
  | a::z => (if needs Q p a (s.1++z) then a::s.1 else s.1,z)
def emit (s : State α) :=
  match s.2 with
  | [] => []
  | a::z => if needs Q p a (s.1++z) then [a] else []
pt_derive step
pt_derive emit

theorem exactScan (F Z : List α) :
    Trace.output (step Q p) (emit Q p) (F,Z) Z.length = scan Q p F Z := by
  induction Z generalizing F with
  | nil => rfl
  | cons a z ih =>
    rw [List.length_cons,Trace.succ,scan]
    by_cases h : needs Q p a (F++z) <;> simp [step,emit,h,ih]

theorem space (F Z : List α) (k : Nat) :
    let s := Trace.state (step Q p) (F,Z) k
    (s.1.length ≤ F.length+k ∧ ∀ a ∈ s.1, a ∈ F++Z) ∧
    (s.2.length ≤ Z.length ∧ ∀ a ∈ s.2, a ∈ F++Z) := by
  induction k with
  | zero => simp [Trace.state]; grind
  | succ k ih =>
    rw [Trace.state]
    generalize Trace.state (step Q p) (F,Z) k = s at *
    obtain ⟨u,v⟩ := s
    cases v with
    | nil =>
      exact ⟨⟨Nat.le.step ih.1.1,ih.1.2⟩,ih.2⟩
    | cons a v =>
      simp only [step,List.length_cons,List.mem_cons] at *
      split <;> grind [List.length_cons]
end Prune

theorem shortCost (X : Scope) (A : X.dom → Type) (K : Kind X A) (c : Codec K)
    (B : X.dom → Type) (L : Kind X B)
    (Q : ∀ i, List (B i)) (hq : Ok L.seq Q)
    (p : ∀ i, B i → A i → Bool) (hp : Ok (L.arr (K.arr (kBool X))) p)
    (F : ∀ i, List (A i)) (hf : Ok K.seq F)
    (Z : ∀ i, List (A i)) (hz : Ok K.seq Z) :
    Ok K.seq (fun i => scan (Q i) (p i) (F i) (Z i)) := by
  let next := fun i => Prune.step (Q i) (p i)
  let out := fun i => Prune.emit (Q i) (p i)
  let R := K.seq.pair K.seq
  have ht : Ok (R.arr R) next := by
    intro Y g v hv
    exact Rules.ConstrainedForest.PT.Prune.step Y _ (K.pre g) _ (L.pre g) _ (hq.weaken g)
      (fun i => p (g i)) (hp.weaken g) v hv
  have ho : Ok (R.arr K.seq) out := by
    intro Y g v hv
    exact Rules.ConstrainedForest.PT.Prune.emit Y _ (K.pre g) _ (L.pre g) _ (hq.weaken g)
      (fun i => p (g i)) (hp.weaken g) v hv
  have hc := FitsOn.mem c (Ok.append hf hz)
  have hl := Limited.of_read hz.length
  have hb := (hc.seq ((Limited.of_read hf.length).add hl)).pair (hc.seq hl)
  have hu := Trace.cost (next:=next) (send:=out) hb (Ok.mk hf hz) hz.length @ht @ho (by
    intro i j hj
    have he := Prune.space (Q i) (p i) (F i) (Z i) j
    exact ⟨⟨Nat.le_trans he.1.1 (Nat.add_le_add_left hj _),he.1.2⟩,he.2⟩)
  exact hu.fst.congr fun i => Prune.exactScan _ _ _ _

abbrev Rules.ConstrainedForest.ShortCover.scan := shortCost
pt_derive ShortCover.choose

section
variable {α β : Type}
def stable (p : β → α → Bool) (q : β) (s : List α) :=
  s.filter (p q) ++ s.filter fun a => !p q a
pt_derive stable

theorem stable_perm (p : β → α → Bool) (s : List α) (u : List β) :
    (u.foldr (stable p) s).Perm s := by
  induction u with
  | nil => exact .refl _
  | cons a u ih => exact (List.filter_append_perm (p a) _).trans ih

theorem stable_line (s : List α) (p : β → α → Bool) (u : List β) :
    u.foldr (stable p) s = PrefixLaw.line s p u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.foldr_cons,PrefixLaw.line,ih]; rfl
end

theorem lineCost (X : Scope) (A : X.dom → Type) (K : Kind X A) (c : Codec K)
    (B : X.dom → Type) (L : Kind X B)
    (s : ∀ i, List (A i)) (hs : Ok K.seq s)
    (p : ∀ i, B i → A i → Bool) (hp : Ok (L.arr (K.arr (kBool X))) p)
    (u : ∀ i, List (B i)) (hu : Ok L.seq u) :
    Ok K.seq (fun i => PrefixLaw.line (s i) (p i) (u i)) := by
  have hr : Ok (L.arr (K.seq.arr K.seq)) (fun i => stable (p i)) := by
    apply Ok.lam2
    intro Y g a ha v hv
    exact Rules.ConstrainedForest.PT.stable Y _ (K.pre g) _ (L.pre g)
      (fun i => p (g i)) (hp.weaken g) a ha v hv
  have hb := (FitsOn.mem c hs).seq (.of_read hs.length)
  have ht := hb.foldr (f:=fun i => stable (p i)) hu hs @hr (by
    intro i v w _
    have hw := stable_perm (p i) (s i) w
    exact ⟨Nat.le_of_eq hw.length_eq,fun _ h => hw.mem_iff.mp h⟩)
  exact ht.congr fun i => stable_line _ _ _
abbrev Rules.ConstrainedForest.PrefixLaw.line := lineCost
end ConstrainedForest.PT
