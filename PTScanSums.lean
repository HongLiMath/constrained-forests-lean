import PTRepresentatives
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Products of rational lists and sums indexed by consecutive pairs. -/
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

theorem mult_fold {α : Type} (xs : List α) (f : α → Rat) :
    (xs.map f).foldr (· * ·) 1 = Law.mult xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.foldr_cons,ih,Law.mult]

theorem Rules.ConstrainedForest.Law.mult (X : Scope) (A : X.dom → Type) (K : Kind X A)
    (s : ∀ i, List (A i)) (h : Ok K.seq s)
    (f : ∀ i, A i → Rat) (hf : Ok (K.arr (kRat X)) f) :
    WQ X (fun i => Law.mult (s i) (f i)) := by
  have hv := Ok.map (p:=f) h @hf
  have ht := Read.one (a:=fun i => (s i).map (f i)) One.product ((Codec.rat X).seq.put hv)
  exact ht.change fun i => congrArg Word.frac (mult_fold _ _)

section
variable {α β : Type}
def adjacent (f : α → β) (b : β) (xs : List α) :=
  List.ofFn fun j : Fin xs.length =>
    ((b::xs.map f)[j.val]'(by simp; omega), xs.get j)
theorem adjacent_cons (f : α → β) (b : β) (a : α) (xs : List α) :
    adjacent f b (a::xs) = (b,a)::adjacent f (f a) xs := by
  unfold adjacent
  rw [List.ofFn_succ]
  rfl
end

pt_derive adjacent

theorem follows_adj {α : Type} [DecidableEq α] (T : FG.Graph α) (xs : List α) :
    (adjacent some none xs).all (fun z => z.1.elim true (fun x => decide (FG.Adj T x z.2))) =
      FG.follows T xs := by
  have tail (a : α) (ys : List α) :
      (adjacent some (some a) ys).all (fun z => z.1.elim true (fun x => decide (FG.Adj T x z.2))) =
        FG.follows T (a::ys) := by
    induction ys generalizing a with
    | nil => rfl
    | cons b ys ih => rw [adjacent_cons,List.all_cons,FG.follows,ih]; rfl
  cases xs with
  | nil => rfl
  | cons a xs => rw [adjacent_cons,List.all_cons,tail]; rfl

open Kruskal
theorem increments_adj {n : Nat} (U : Group n → Rat) (f : Rat → Rat) (z : Rat) (xs : Log n) :
    rs (adjacent Merge.p z xs) (fun a => (f a.2.p - f a.1)*U a.2.B) = increments U f z xs := by
  induction xs generalizing z with
  | nil => rfl
  | cons q qs ih => rw [adjacent_cons,rs_cons,ih,increments]

pt_via FG.follows using follows_adj
pt_via Kruskal.increments using increments_adj
end ConstrainedForest.PT
