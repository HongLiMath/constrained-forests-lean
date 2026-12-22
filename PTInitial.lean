import PTDescent
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Child masks of a valid pivot conserve cardinality. The guard ensures the same bound for general supplied tables, including empty masks. -/
open Strata Planar Kruskal BSet
noncomputable abbrev kMetric (X : Scope) (n : X.dom → Nat) :=
  (kFin X n).arr ((kFin X n).arr (kRat X))

variable {n : Nat}
def subballs (u : Table n) (B : Mask n) :=
  let q := pivot B u
  if 0 < q.p then if fitsPivot B q then q.kids else [] else []

def firstLabel (u : Table n) (B : Mask n) :=
  let q := pivot B u
  if 0 < q.p then if fitsPivot B q then [q] else [] else []

pt_derive Strata.room
pt_derive Strata.fitsPivot
pt_derive subballs
pt_derive firstLabel

theorem ballsSize (u : Table n) (B : Mask n) :
    ((subballs u B).map room).sum ≤ room B := by
  simp only [subballs]
  split
  · split
    next h => exact of_decide_eq_true h
    exact Nat.zero_le _
  exact Nat.zero_le _

theorem assemble (u : Table n) (j : Nat) (B : Mask n) :
    Strata.build u (j+1) B = firstLabel u B ++ (subballs u B).flatMap (Strata.build u j) := by
  simp only [Strata.build,firstLabel,subballs]
  split
  · split <;> rfl
  rfl

theorem initialCost (X : Scope) (n : X.dom → Nat) (hn : WI X n)
    (u : ∀ i, Table (n i)) (hu : Ok (kMetric X n) u) (k : X.dom → Nat) (hk : WI X k)
    (s : ∀ i, Mask (n i)) (hs : Ok (kMask X n) s) :
    Ok (kBook X n) (fun i => Strata.build (u i) (k i) (s i)) := by
  have hf : Ok ((kMask X n).arr (kMask X n).seq) (fun i => subballs (u i)) := by
    intro Y r x hx
    exact Rules.ConstrainedForest.PT.subballs Y _ (hn.pull r) (fun i => u (r i))
      (hu.weaken r) x hx
  have hg : Ok ((kMask X n).arr (kBook X n)) (fun i => firstLabel (u i)) := by
    intro Y r x hx
    exact Rules.ConstrainedForest.PT.firstLabel Y _ (hn.pull r) (fun i => u (r i))
      (hu.weaken r) x hx
  have hw := Rules.ConstrainedForest.Strata.room X n hn s @hs
  exact Descent.cost (f:=fun i => subballs (u i)) (g:=fun i => firstLabel (u i))
    (fun _ => room) (fun _ _ => Nat.le_max_left ..) (fun i => ballsSize (u i))
    (fun i => Strata.build (u i)) (fun _ _ => rfl) (fun i => assemble (u i))
    @hf @hg @hs hk hw (fun _ _ => (Fits.mask hn).on.weaken fun _ _ _ => trivial)

abbrev Rules.ConstrainedForest.Strata.build := initialCost
pt_derive Strata.hierarchy
pt_derive Instance.TrailSystem.book
end ConstrainedForest.PT
