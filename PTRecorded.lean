import PTVotes
import PTGreedy
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Log a support index instead of a chosen object. In particular an object can itself contain functions on a large domain. -/
open Law
namespace Votes
variable {α β γ : Type}

theorem mapped (w : γ → Rat) (g : β → γ) (s : List β) :
    (argmin (fun a => w (g a)) s).map g = argmin w (s.map g) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.map_cons,argmin,argmin,← ih]
    cases argmin (fun a => w (g a)) s with
    | none => rfl
    | some b => by_cases h : w (g a) ≤ w (g b) <;> simp [h]

def index (v : Law β) (g : β → Rat) :=
  ((argmin (fun j : Fin v.length => g (v.get j).val)
    (List.finRange v.length)).map Fin.val).getD v.length

def atIndex (d : β) (v : Law β) (n : Nat) :=
  if h : n < v.length then (v.get ⟨n,h⟩).val else d

theorem index_ok (v : Law β) (d : β) (g : β → Rat) :
    index v g ≤ v.length ∧ atIndex d v (index v g) = v.pickLow d g := by
  have hv : (List.finRange v.length).map v.get = v := by
    apply List.ext_getElem <;> simp
  have he := mapped (fun a : Outcome β => g a.val) v.get (List.finRange v.length)
  rw [hv] at he
  unfold index pickLow
  rw [← he]
  cases argmin (fun j : Fin v.length => g (v.get j).val) (List.finRange v.length) with
  | none => simp [atIndex]
  | some j =>
    change j.val ≤ v.length ∧ atIndex d v j.val = (v.get j).val
    exact ⟨Nat.le_of_lt j.isLt,by rw [atIndex,dif_pos j.isLt]⟩

def decode (d : β) (m : α → Law β) (t : Table α Nat) :=
  t.map (fun p => (p.1,atIndex d (m p.1) p.2))

def indices (m : α → Law β) (s : List α) :=
  s.flatMap (fun i => List.range ((m i).length+1))

variable [DecidableEq α]
variable (P Q : Charge α β) (d : β) (f : (α → Law β) → Rat) (m : α → Law β)

def logStep (t : Table α Nat) (i : α) :=
  let a := decode d m t
  let r := current m a
  let g := fun x => let u := setSource r i x
                    tally P Q d f m a u + P i (readOut d r) u
  let n := ((t.find? fun p => decide (i=p.1)).map Prod.snd).getD (index (m i) g)
  (i,n)::t

pt_derive index
pt_derive atIndex
pt_derive decode
pt_derive indices
pt_derive logStep

theorem logStep_eq (t : Table α Nat) (i : α) :
    decode d m (logStep P Q d f m t i) = write P Q d f m (decode d m t) i := by
  let r := current m (decode d m t)
  let g := fun x => let u := setSource r i x
                    tally P Q d f m (decode d m t) u + P i (readOut d r) u
  suffices atIndex d (m i)
      (((t.find? fun p => decide (i=p.1)).map Prod.snd).getD (index (m i) g)) =
      (r i).pickLow d g from congrArg (fun v => (i,v)::decode d m t) this
  change _ = (current m (decode d m t) i).pickLow d g
  rw [current,decode,List.find?_map]
  cases e : t.find? (fun p => decide (i=p.1)) with
  | none =>
    simpa [Function.comp_def,e] using (index_ok (m i) d g).2
  | some a =>
    have ht := List.find?_some e
    have ha : i=a.1 := of_decide_eq_true ht
    subst i
    simp [Function.comp_def,e,pickLow,Law.pure,argmin]

theorem log_eq (s : List α) :
    current m (decode d m (s.foldl (logStep P Q d f m) [])) = sweep P Q d s f m := by
  have hh : ∀ (u : List α) (t : Table α Nat),
      decode d m (u.foldl (logStep P Q d f m) t) =
        u.foldl (write P Q d f m) (decode d m t) := by
    intro u
    induction u with
    | nil => intro; rfl
    | cons i u ih => intro t; rw [List.foldl_cons,ih,logStep_eq,List.foldl_cons]
  rw [hh]
  exact sweep_eq _ _ _ _ _ _

theorem log_mem (s : List α) (i : α) (hi : i ∈ s) (t : Table α Nat)
    (ht : ∀ z ∈ t, z.1 ∈ s ∧ z.2 ∈ indices m s) :
    ∀ z ∈ logStep P Q d f m t i, z.1 ∈ s ∧ z.2 ∈ indices m s := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · refine ⟨hi,?_⟩
    suffices ∀ g : β → Rat,
        ((t.find? fun p => decide (i=p.1)).map Prod.snd).getD (index (m i) g) ∈ indices m s from
      this (fun x =>
                    let a := decode d m t
                    let r := current m a
                    let u := setSource r i x
                    tally P Q d f m a u + P i (readOut d r) u)
    intro g
    cases e : t.find? (fun p => decide (i=p.1)) with
    | none => exact List.mem_flatMap.mpr ⟨i,hi,List.mem_range.mpr
        (Nat.lt_succ_of_le (index_ok (m i) d g).1)⟩
    | some a => exact (ht a (List.mem_of_find?_eq_some e)).2
  exact ht _ hz

theorem log_size (s : List α) (u : List α) (h : ∀ a ∈ u, a ∈ s) :
    let t := u.foldl (logStep P Q d f m) []
    t.length ≤ u.length ∧ ∀ z ∈ t, z.1 ∈ s ∧ z.2 ∈ indices m s := by
  have aux : ∀ (v : List α) (r : Table α Nat), (∀ a ∈ v, a ∈ s) →
      (∀ z ∈ r, z.1 ∈ s ∧ z.2 ∈ indices m s) →
      let z := v.foldl (logStep P Q d f m) r
      z.length ≤ r.length+v.length ∧ ∀ a ∈ z, a.1 ∈ s ∧ a.2 ∈ indices m s := by
    intro v
    induction v with
    | nil => intro r _ hr; exact ⟨Nat.le_refl _,hr⟩
    | cons a v ih =>
      intro r hh hr
      have hx := ih (logStep P Q d f m r a) (fun x hx => hh x (List.mem_cons_of_mem _ hx))
        (log_mem P Q d f m s a (hh _ List.mem_cons_self) r hr)
      rw [List.foldl_cons,List.length_cons]
      exact ⟨Nat.le_trans hx.1 (by simp only [logStep,List.length_cons]; omega),hx.2⟩
  simpa using aux u [] h (by simp)

end Votes
end ConstrainedForest.PT
