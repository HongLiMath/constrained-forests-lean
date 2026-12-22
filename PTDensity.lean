import PTMenus
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! First phase. Unroll up to the absolute arity limit. Even on ill-formed lists, contraction can add at most one entry per step. -/
open Cuts Strata Planar BSet FG

variable {n : Nat}
def penaltyPick (w : Mask n → Mask n → Rat) (t : Rat) (V : List (Mask n))
    (Y : List (List (Mask n))) :=
  (argmin (penalty w t) (Y.filter fun S => decide (2 ≤ S.length))).getD V

def bottomEntry (p : Rat) (k : Nat) (V S : List (Mask n)) (f : Mask n → Book n) (L : Book n) :=
  if k=0 then [] else if S.length < V.length then L else combineAt p S f

pt_derive penaltyPick
pt_derive bottomEntry
theorem bottomEntry_eq (w : Mask n → Mask n → Rat) (t p : Rat) (k : Nat)
    (V : List (Mask n)) (f : Mask n → Book n) :
    let S := densest V w t
    let r := bottom (fun U => densest U w t) p
    bottomEntry p k V S f (r (k-1) (shrink V S) (plugIn p S f)) = r k V f := by
  cases k <;> simp [bottomEntry,bottom]

noncomputable abbrev kMatrix (X : Scope) (n : X.dom → Nat) :=
  (kMask X n).arr ((kMask X n).arr (kRat X))

theorem bottomCost (X : Scope) (n : X.dom → Nat) (hn : WI X n)
    (w : ∀ i, Mask (n i) → Mask (n i) → Rat) (hw : Ok (kMatrix X n) w)
    (t : X.dom → Rat) (ht : WQ X t) (p : X.dom → Rat) (hp : WQ X p)
    (b a : Nat) (k : X.dom → Nat) (hk : WI X k) (hk' : ∀ i, k i ≤ b)
    (V : ∀ i, List (Mask (n i))) (hV : Ok (kMask X n).seq V) (hV' : ∀ i, (V i).length ≤ a)
    (f : ∀ i, Mask (n i) → Book (n i)) (hf : Ok ((kMask X n).arr (kBook X n)) f) :
    Ok (kBook X n) (fun i =>
      bottom (fun U => densest U (w i) (t i)) (p i) (k i) (V i) (f i)) := by
  induction b generalizing a k V f with
  | zero =>
    exact (Ok.nil (kBranch X n)).congr fun i => by rw [Nat.eq_zero_of_le_zero (hk' i),bottom]
  | succ b ih =>
    let S := fun i => densest (V i) (w i) (t i)
    have hs : Ok (kMask X n).seq S := by
      have hy := menuCost a V hV
      apply (Rules.ConstrainedForest.PT.penaltyPick X n hn w @hw t ht V hV _ hy).congr
      intro i
      rw [List.take_of_length_le (hV' i)]
      rfl
    have hu := Rules.ConstrainedForest.Cuts.shrink X n hn V hV S hs
    have hl : ∀ i, (shrink (V i) (S i)).length ≤ a+1 := by
      intro i
      rw [shrink,List.length_append]
      exact Nat.succ_le_succ (Nat.le_trans (List.length_filter_le ..) (hV' i))
    let u := fun i => plugIn (p i) (S i) (f i)
    have hg : Ok ((kMask X n).arr (kBook X n)) u := by
      intro Y g A hA
      exact Rules.ConstrainedForest.Cuts.plugIn Y _ (hn.pull g) _ (hp.pull g) _
        (hs.weaken g) (fun i => f (g i)) (hf.weaken g) A hA
    have hk2 := Read.two (a:=k) (b:=fun _ => 1) Two.nsub hk (Read.const _)
    have hr := ih (a+1) (fun i => k i-1) hk2 (fun i => by dsimp only; have := hk' i; omega) _ hu hl u @hg
    exact (Rules.ConstrainedForest.PT.bottomEntry X n hn p hp k hk V hV S hs f @hf _ hr).congr
      fun i => bottomEntry_eq _ _ _ _ _ _

def densePrefix (limit : Nat) (w : Mask n → Mask n → Rat) (t : Rat) (q : Branch n) :=
  denseBook w t {q with kids := q.kids.take limit}

theorem prefixDenseCost (limit : Nat) (X : Scope) (n : X.dom → Nat) (hn : WI X n)
    (w : ∀ i, Mask (n i) → Mask (n i) → Rat) (hw : Ok (kMatrix X n) w)
    (t : X.dom → Rat) (ht : WQ X t) (q : ∀ i, Branch (n i)) (hq : Ok (kBranch X n) q) :
    Ok (kBook X n) (fun i => densePrefix limit (w i) (t i) (q i)) := by
  have h : Ok (kMask X n).seq (fun i => (q i).kids) := hq.2.1
  have hv := h.take (n:=fun _ => limit) (Read.const _)
  exact bottomCost X n hn w @hw t ht _ hq.2.2 limit limit _ hv.length
    (fun _ => List.length_take_le ..) _ hv (fun _ => List.length_take_le ..)
    (fun _ _ => []) (by intro Y g A hA; exact Ok.nil ((kBranch X n).pre g))

def boundedDense (w : Mask n → Mask n → Rat) (t : Rat) (q : Branch n) :=
  densePrefix arityLimit w t q

abbrev Rules.ConstrainedForest.PT.boundedDense :=
  prefixDenseCost _root_.ConstrainedForest.arityLimit

open Instance.TrailSystem Kruskal
theorem prepared_eq {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n) :
    boundedDense (H.pairMass d M) (firstPower 10) q = H.preliminary d M q := rfl
end ConstrainedForest.PT
