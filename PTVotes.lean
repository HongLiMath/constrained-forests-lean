import PTShort
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! A finite assignment list realizes the conditional-expectation sweep. At each score evaluation the before and after assignments are suffixes of this list. -/
open Law
namespace Votes
variable {α β : Type} [DecidableEq α]
abbrev Table (α β : Type) := List (α × β)
abbrev Charge (α β : Type) := α → (α → β) → (α → Law β) → Rat

def current (m : α → Law β) (t : Table α β) (i : α) :=
  (t.find? (fun p => decide (i=p.1))).elim (m i) (fun z => Law.pure z.2)

def notes (t : Table α β) :=
  List.ofFn fun j : Fin t.length => ((t.get j).1,t.drop (j.val+1),t.drop j.val)

variable (P Q : Charge α β) (d : β) (f : (α → Law β) → Rat) (m : α → Law β)

def tally (t : Table α β) (u : α → Law β) :=
  f u + rs (notes t) (fun p =>
    P p.1 (readOut d (current m p.2.1)) u + Q p.1 (readOut d (current m p.2.2)) u)

def write (t : Table α β) (i : α) :=
  let r := current m t
  let g := fun u => tally P Q d f m t u + P i (readOut d r) u
  (i,(r i).pickLow d (fun x => g (setSource r i x)))::t

def values (d : β) (m : α → Law β) (s : List α) :=
  d :: s.flatMap (fun a => (m a).map Outcome.val)

pt_derive current
pt_derive notes
pt_derive tally
pt_derive write
pt_derive values

theorem current_cons (i : α) (v : β) (t : Table α β) :
    current m ((i,v)::t) = setSource (current m t) i v := by
  funext j
  by_cases h : j=i <;> simp [current,setSource,h]

omit [DecidableEq α] in
theorem notes_cons (i : α) (v : β) (t : Table α β) :
    notes ((i,v)::t) = (i,t,(i,v)::t)::notes t := by
  unfold notes
  rw [List.ofFn_succ]
  rfl

theorem tally_cons (i : α) (v : β) (t : Table α β) :
    tally P Q d f m ((i,v)::t) =
      fun u => tally P Q d f m t u + P i (readOut d (current m t)) u +
        Q i (readOut d (current m ((i,v)::t))) u := by
  funext u
  unfold tally
  rw [notes_cons,rs_cons]
  exact (show ∀ a b c e : Rat, a+(b+c+e)=a+e+b+c by intros; grind) _ _ _ _

theorem record (i : α) (t : Table α β) :
    current m (write P Q d f m t i) =
      stepSource (fun u => tally P Q d f m t u + P i (readOut d (current m t)) u) d (current m t) i :=
  current_cons m _ _ _

theorem asSweep (s : List α) (t : Table α β) :
    current m (s.foldl (write P Q d f m) t) =
      sweep P Q d s (tally P Q d f m t) (current m t) := by
  induction s generalizing t with
  | nil => rfl
  | cons a s ih =>
    rw [List.foldl_cons,ih,sweep]
    have he : tally P Q d f m (write P Q d f m t a) =
        fun u => tally P Q d f m t u + P a (readOut d (current m t)) u +
          Q a (readOut d (current m (write P Q d f m t a))) u := tally_cons _ _ _ _ _ _ _ _
    rw [he,record]

theorem sweep_eq (s : List α) :
    current m (s.foldl (write P Q d f m) []) = sweep P Q d s f m := by
  have hh : tally P Q d f m [] = f := by
    funext u
    change f u+0 = f u
    rw [Rat.add_zero]
  rw [asSweep,hh]
  rfl

theorem write_mem (s : List α) (i : α) (hi : i ∈ s) (t : Table α β)
    (ht : ∀ z ∈ t, z.1 ∈ s ∧ z.2 ∈ values d m s) :
    ∀ z ∈ write P Q d f m t i, z.1 ∈ s ∧ z.2 ∈ values d m s := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · refine ⟨hi,?_⟩
    have hv : ∀ u ∈ current m t i, u.val ∈ values d m s := by
      intro u hu
      unfold current at hu
      cases e : t.find? (fun p => decide (i=p.1)) with
      | none =>
        rw [e] at hu
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨i,hi,List.mem_map.mpr ⟨u,hu,rfl⟩⟩)
      | some a =>
        rw [e] at hu
        have he : (Law.pure a.2).Occurs u.val := ⟨u,hu,rfl⟩
        rw [← (occurs_pure _ _).mp he]
        exact (ht _ (List.mem_of_find?_eq_some e)).2
    have pick : ∀ g, (current m t i).pickLow d g ∈ values d m s := by
      intro g
      unfold pickLow
      cases e : argmin (fun a => g a.val) (current m t i) with
      | none => exact List.mem_cons_self
      | some a => exact hv a (argmin_spec e).1
    exact pick (fun x => let u := setSource (current m t) i x; tally P Q d f m t u + P i (readOut d (current m t)) u)
  exact ht _ hz

theorem size (s : List α) (u : List α) (h : ∀ a ∈ u, a ∈ s) :
    let t := u.foldl (write P Q d f m) []
    t.length ≤ u.length ∧ ∀ z ∈ t, z.1 ∈ s ∧ z.2 ∈ values d m s := by
  have aux : ∀ (v : List α) (r : Table α β), (∀ a ∈ v, a ∈ s) →
      (∀ z ∈ r, z.1 ∈ s ∧ z.2 ∈ values d m s) →
      let z := v.foldl (write P Q d f m) r
      z.length ≤ r.length+v.length ∧ ∀ a ∈ z, a.1 ∈ s ∧ a.2 ∈ values d m s := by
    intro v
    induction v with
    | nil => intro r _ hr; exact ⟨Nat.le_refl _,hr⟩
    | cons a v ih =>
      intro r hh hr
      have hx := ih (write P Q d f m r a) (fun x hx => hh x (List.mem_cons_of_mem _ hx))
        (write_mem P Q d f m s a (hh _ List.mem_cons_self) r hr)
      rw [List.foldl_cons,List.length_cons]
      exact ⟨Nat.le_trans hx.1 (by simp only [write,List.length_cons]; omega),hx.2⟩
  simpa using aux u [] h (by simp)

theorem lock_eq (s : List α) :
    sweep (fun _ _ _ => 0) (fun _ _ _ => 0) d s f m = lock f d m s := by
  unfold lock
  induction s generalizing m with
  | nil => rfl
  | cons a s ih => simp only [sweep,List.foldl_cons,Rat.add_zero,ih]
end Votes
end ConstrainedForest.PT
