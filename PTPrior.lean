import PTBoundedNear
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! A scan stops at the first matching parent. Its accumulated list is stored using the sum of the individual output budgets, with elements drawn from the concatenation of the local supports. -/
open Strata
namespace HistoryScan
variable {n : Nat} {α : Type}
def previously (L : Book n) (r : Branch n) :=
  L.take (position (fun q => decide (q.top=r.top)) L)
def joinStep (step : List α → Branch n → List α) (xs : List α) (q : Branch n) :=
  xs ++ step xs q
pt_derive previously
pt_derive joinStep

theorem functional (step : List α → Branch n → List α) (L : Book n) (r : Branch n) (xs : List α) :
    (previously L r).foldl (joinStep step) xs = prior step L xs r := by
  induction L generalizing xs with
  | nil => rfl
  | cons q L ih =>
    have he : previously (q::L) r =
        if q.top=r.top then [] else q::previously L r := by
      by_cases h : q.top=r.top <;> simp [previously,position,h]
    rw [prior,he]
    split
    · rfl
    rw [List.foldl_cons,ih]
    rfl

theorem bounded (step : List α → Branch n → List α)
    (b : Branch n → Nat) (a : Branch n → List α)
    (h : ∀ xs q, (step xs q).length ≤ b q ∧ InSet (a q) (step xs q))
    (u : Book n) (xs : List α) :
    (u.foldl (joinStep step) xs).length ≤ xs.length+(u.map b).sum ∧
      InSet (xs ++ u.flatMap a) (u.foldl (joinStep step) xs) := by
  induction u generalizing xs with
  | nil => simp [InSet]
  | cons q u ih =>
    have hh := ih (xs ++ step xs q)
    rw [List.foldl_cons,joinStep,List.map_cons,List.sum_cons,List.flatMap_cons]
    refine ⟨Nat.le_trans hh.1 ?_,?_⟩
    · rw [List.length_append]
      have := (h xs q).1
      omega
    intro x hx
    have hu := hh.2 x hx
    simp only [List.mem_append] at hu ⊢
    exact hu.elim (fun he => he.elim Or.inl (fun e => .inr (.inl ((h xs q).2 x e))))
      (fun e => .inr (.inr e))

theorem cost {X : Scope} {A : X.dom → Type} {K : Kind X A} {n : X.dom → Nat}
    {b : ∀ i, Branch (n i) → Nat} {a : ∀ i, Branch (n i) → List (A i)}
    {step : ∀ i, List (A i) → Branch (n i) → List (A i)} {L : ∀ i, Book (n i)}
    {r : ∀ i, Branch (n i)}
    (c : Codec K) (hn : WI X n) (hl : Ok (kBook X n) L) (hr : Ok (kBranch X n) r)
    (hs : Ok (K.seq.arr ((kBranch X n).arr K.seq)) step)
    (hb : Ok ((kBranch X n).arr (kNat X)) b)
    (ha : Ok ((kBranch X n).arr K.seq) a)
    (h : ∀ i xs q, (step i xs q).length ≤ b i q ∧ InSet (a i q) (step i xs q)) :
    Ok K.seq (fun i => prior (step i) (L i) [] (r i)) := by
  have hv := Rules.ConstrainedForest.PT.HistoryScan.previously X n hn L hl r hr
  have hu := Ok.flatMap (p:=a) hv @ha
  have hw := Ok.sumNat (Ok.map (p:=b) hv @hb)
  have hf := (FitsOn.mem c hu).seq (.of_read hw)
  let g := fun i => joinStep (step i)
  have hg : Ok (K.seq.arr ((kBranch X n).arr K.seq)) g := by
    apply Ok.lam2
    intro Y f t ht q hq
    exact Rules.ConstrainedForest.PT.HistoryScan.joinStep Y _ (hn.pull f) _ (K.pre f)
      (fun i => step (f i)) (hs.weaken f) t ht q hq
  apply Ok.congr _ (fun i => functional (step i) (L i) (r i) [])
  refine hf.foldl (f:=g) hv (Ok.nil _) @hg ?_
  intro i u v he
  have hz := bounded (step i) (b i) (a i) (h i) u []
  rw [he,List.map_append,Stack.add_load,List.flatMap_append]
  simp only [List.length_nil,Nat.zero_add,List.nil_append] at hz
  exact ⟨Nat.le_trans hz.1 (Nat.le_add_right ..),fun x hx =>
    List.mem_append.mpr (.inl (hz.2 x hx))⟩
end HistoryScan
end ConstrainedForest.PT
