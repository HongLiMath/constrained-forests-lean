import PTVoting
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! In every dynamic-programming row the stored list is bounded by the window width, including on inputs with repeated or unordered coordinates. -/
open Rect
variable {α : Type} (P : List α) (x y : α → Nat) (c : α → Rat)

def shortRow (W : Window) (S : List α) :=
  S.length ≤ W.2-W.1 ∧ ∀ p ∈ S, p ∈ P

theorem pullShort (W : Window) (F : Table α) (h : ∀ z ∈ F, shortRow P z.1 z.2) :
    shortRow P W (pull F W) := by
  induction F with
  | nil => simp [pull,shortRow]
  | cons z F ih =>
    obtain ⟨U,S⟩ := z
    rw [pull]
    split
    next he => subst W; exact h _ List.mem_cons_self
    exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

variable [DecidableEq α] (R : List Box) (n : Nat)
def fillRows (F : Table α) :=
  (windows P x n).map fun W => (W,optimum P x y c R F W)
pt_derive fillRows

theorem optShort (W : Window) (F : Table α) (h : ∀ z ∈ F, shortRow P z.1 z.2) :
    shortRow P W (optimum P x y c R F W) := by
  unfold optimum
  cases e : argmin (fun S => rs S c) ((options P x F W).filter (valid P x y R W)) with
  | none => simp [shortRow]
  | some S =>
    change shortRow P W S
    rcases List.mem_cons.mp (List.mem_filter.mp (argmin_spec e).1).1 with rfl|hs
    · simp [shortRow]
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    obtain ⟨hm,hl⟩ := List.mem_filter.mp hp
    simp only [live,decide_eq_true_iff] at hl
    have hb := pullShort P (before x W p) F h
    have ha := pullShort P (after x W p) F h
    unfold shortRow at ha hb ⊢
    simp only [before,after,joinAt,List.length_cons,List.length_append,List.mem_cons,
      List.mem_append] at ha hb ⊢
    exact ⟨by omega,by grind⟩

theorem tableRows (k : Nat) :
    (table P x y c R n k).length ≤ (windows P x n).length ∧
    ∀ z ∈ table P x y c R n k, z.1 ∈ windows P x n ∧ shortRow P z.1 z.2 := by
  induction k with
  | zero => simp [table]
  | succ k ih =>
    rw [table]
    refine ⟨by simp,?_⟩
    intro z hz
    obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hz
    exact ⟨hW,optShort P x y c R _ _ (fun z hz => (ih.2 z hz).2)⟩

noncomputable abbrev kWin (X : Scope) := (kNat X).pair (kNat X)
noncomputable abbrev kRows {X : Scope} {A : X.dom → Type} (K : Kind X A) :=
  ((kWin X).pair K.seq).seq

theorem windowTableCost (X : Scope) (A : X.dom → Type) (K : Kind X A) (a : Codec K)
    (P : ∀ i, List (A i)) (hp : Ok K.seq P)
    (x : ∀ i, A i → Nat) (hx : Ok (K.arr (kNat X)) x)
    (y : ∀ i, A i → Nat) (hy : Ok (K.arr (kNat X)) y)
    (c : ∀ i, A i → Rat) (hc : Ok (K.arr (kRat X)) c)
    (e : ∀ i, DecidableEq (A i)) (R : X.dom → List Box)
    (hr : Ok (Shape.ConstrainedForest.Rect.Box X).seq R)
    (n : X.dom → Nat) (hn : WI X n) (k : X.dom → Nat) (hk : WI X k) :
    Ok (kRows K) (fun i => @table (A i) (P i) (x i) (y i) (c i) (e i) (R i) (n i) (k i)) := by
  have hw := Rules.ConstrainedForest.Rect.windows X A K P hp x @hx n hn
  let d := (Codec.nat X).pair (Codec.nat X)
  have ha := (FitsOn.mem a hp).seq (Limited.size d.seq hw)
  have hb := ((FitsOn.mem d hw).pair ha).seq (.of_read hw.length)
  refine hb.iterate (fun i => @table (A i) (P i) (x i) (y i) (c i) (e i) (R i) (n i))
    hk ?_ (Ok.nil _) ?_
  · intro i j _
    have h := @tableRows (A i) (P i) (x i) (y i) (c i) (e i) (R i) (n i) j
    refine ⟨h.1,?_⟩
    intro z hz
    obtain ⟨hu,hl,hm⟩ := h.2 z hz
    refine ⟨hu,?_,hm⟩
    apply Nat.le_trans _ (le_arr (d.enc i) hu)
    change z.2.length ≤ z.1.1+1+(z.1.2+1)+1
    omega
  intro Y f j _ _ hj
  have hm := Rules.ConstrainedForest.PT.fillRows Y _ (K.pre f) (a.pre f) _ (hp.weaken f)
    (fun i => x (f i)) (hx.weaken f) (fun i => y (f i)) (hy.weaken f)
    (fun i => c (f i)) (hc.weaken f) (fun i => e (f i)) _ (hr.weaken f) _ (hn.pull f) _ hj
  exact hm.congr fun i => by simp only [table,fillRows]

abbrev Rules.ConstrainedForest.Rect.table := windowTableCost
pt_derive Rect.solve
pt_derive Strata.keepHops
pt_derive Instance.TrailSystem.assign
pt_derive Instance.TrailSystem.discounted
pt_derive Instance.TrailSystem.Trades.fix
end ConstrainedForest.PT
