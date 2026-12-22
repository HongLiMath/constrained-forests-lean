import PTScanSums
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! The bracket endpoints always lie in the finite list of supplied breakpoints and original endpoints. -/
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

theorem Ok.lam2 {f : ∀ i, A i → B i → D i}
    (h : ∀ {Y : Scope} (g : Y ⟶ₚ X) (a : ∀ i, A (g i)), Ok (K.pre g) a →
      ∀ b : ∀ i, B (g i), Ok (L.pre g) b → Ok (U.pre g) (fun i => f (g i) (a i) (b i))) :
    Ok (K.arr (L.arr U)) f := by
  intro Y g a ha Z u b hb
  have hv : Ok (K.pre g) a := ha
  exact h (g ∘ₚ u) _ (hv.weaken u) b hb

def adjust (f : Rat → Rat) (b : Rat) (u : Rat × Rat) (t : Rat) :=
  if u.1 < t ∧ t < u.2 then
    if b < f t then (t,u.2) else (u.1,t)
  else u

pt_derive adjust

theorem adjust_eq (f : Rat → Rat) (b : Rat) (xs : List Rat) (l r : Rat) :
    xs.foldl (adjust f b) (l,r) = narrow f b xs l r := by
  induction xs generalizing l r with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,narrow]
    unfold adjust
    split <;> try split
    all_goals exact ih _ _

theorem adjust_range (f : Rat → Rat) (b : Rat) (xs : List Rat) (l r : Rat) :
    let u := xs.foldl (adjust f b) (l,r)
    u.1 ∈ l::r::xs ∧ u.2 ∈ l::r::xs := by
  induction xs generalizing l r with
  | nil => simp
  | cons x xs ih =>
    let z := adjust f b (l,r) x
    have hz : z.1 ∈ [l,r,x] ∧ z.2 ∈ [l,r,x] := by
      simp only [z,adjust]
      split <;> try split
      all_goals simp
    have h := ih z.1 z.2
    have hh : ∀ a ∈ z.1::z.2::xs, a ∈ l::r::x::xs := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at *
      grind
    exact ⟨hh _ h.1,hh _ h.2⟩

theorem Rules.ConstrainedForest.narrow (X : Scope) (f : X.dom → Rat → Rat)
    (hf : Ok ((kRat X).arr (kRat X)) f) (b : X.dom → Rat) (hb : WQ X b)
    (s : X.dom → List Rat) (hs : Ok (kRat X).seq s)
    (l : X.dom → Rat) (hl : Ok (kRat X) l) (r : X.dom → Rat) (hr : Ok (kRat X) r) :
    Ok ((kRat X).pair (kRat X)) (fun i => narrow (f i) (b i) (s i) (l i) (r i)) := by
  let L := (kRat X).pair (kRat X)
  let c := Codec.rat X
  have h0 := Limited.size c.seq (Ok.cons hl (Ok.cons hr hs))
  have hu : Ok (L.arr ((kRat X).arr L)) (fun i => adjust (f i) (b i)) := by
    apply Ok.lam2
    intro Y g a ha t ht
    exact Rules.ConstrainedForest.PT.adjust Y (fun i => f (g i)) (hf.weaken g) _ (hb.pull g) a ha t ht
  apply Ok.congr _ (fun i => adjust_eq (f i) (b i) (s i) (l i) (r i))
  refine Ok.foldl (c.pair c) ((h0.add h0).add (.const X 1)) ?_ hs (Ok.mk hl hr) @hu
  intro i u v e
  have he := adjust_range (f i) (b i) u (l i) (r i)
  have hh : ∀ a ∈ l i :: r i :: u, a ∈ l i :: r i :: s i := by
    simp only [e,List.mem_cons,List.mem_append]
    grind
  exact Nat.add_le_add_right (Nat.add_le_add (le_arr Word.frac (hh _ he.1))
    (le_arr Word.frac (hh _ he.2))) _

theorem top_in (xs : List Rat) : topValue xs ∈ 0 :: xs := by
  induction xs with
  | nil => simp [topValue]
  | cons x xs ih =>
    rw [topValue]
    split <;> simp only [List.mem_cons] at * <;> grind

theorem top_as_max (xs : List Rat) :
    (argmin (fun a => -a) (0::xs)).getD 0 = topValue xs := by
  cases e : argmin (fun a => -a) (0::xs) with
  | none => have h := argmin_empty.mp e; contradiction
  | some b =>
    obtain ⟨hm,hl⟩ := argmin_spec e
    have h₁ := hl _ (top_in xs)
    have h₂ := top_spec xs
    change b = topValue xs
    apply Rat.le_antisymm
    · rcases List.mem_cons.mp hm with h|h
      · rw [h]; exact h₂.1
      exact h₂.2 b h
    exact (show ∀ a c : Rat, -a ≤ -c → c ≤ a by intros; grind) _ _ h₁

pt_via topValue using top_as_max
end ConstrainedForest.PT
