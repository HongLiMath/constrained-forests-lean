import ShapeSides
/-! The actual link capacity in a prescribed slot equals its matrix entry. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n)

def fitsSlot (v : FG.Edge I.Cut) (e : Link I) :=
  joins (up v.1) (up v.2) e.src e.dst
def slotEntry (v : FG.Edge I.Cut) (e : Link I) := e.rate H*ind (fitsSlot v e)
def slotTotal (v : FG.Edge I.Cut) := rs (H.localList d M q) (H.slotEntry v)
def slotLaw (v : FG.Edge I.Cut) := Law.proportional (H.localList d M q) (H.slotEntry v)
def slotRate (v : FG.Edge I.Cut) (e : Link I) := (1/H.slotTotal d M q v)*H.slotEntry v e

variable {H d M q} {r : Branch I.n} {A B C : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {L : Book I.n} {U V : Position I}
    {G T : FG.Graph I.Cut} {v : FG.Edge I.Cut} {t p j w : Rat}
    {g : FG.Edge I.Cut → Link I} {xs : List (Link I)} 

theorem fits_across (hl : q.Legal) (ha : A ∈ q.kids) (hb : B ∈ q.kids) (hne : A ≠ B)
    (he : fitsSlot (A,B) e = true) : e.across A=true ∧ e.across B=true := by
  simp only [fitsSlot,joins,Bool.or_eq_true,Bool.and_eq_true] at he
  rcases he with he|he
  · exact across_of_ends hl ha hb hne he.1 he.2
  · exact (across_of_ends hl hb ha (Ne.symm hne) he.1 he.2).symm

theorem slot_total_eq (hl : q.Legal) (ha : A ∈ q.kids) (hb : B ∈ q.kids) (hne : A ≠ B) :
    H.slotTotal d M q (A,B) = H.shared d M A B := by
  rw [slotTotal,localList,rs_filter,shared,←spend_eval]
  apply rs_congr
  intro e _
  change ind (e.localAt q)*H.slotEntry (A,B) e=e.rate H*ind (fitsSlot (A,B) e)
  cases he : fitsSlot (A,B) e with
  | false => simp [slotEntry,he]
  | true =>
    have hh := fits_across hl ha hb hne he
    simp [slotEntry,he,across_local hl ha hb hne hh.1 hh.2]

theorem Placed.entry_nn (h : H.Placed d y) (hm : H.Ready M) (q : Branch I.n) (v : FG.Edge I.Cut) :
    Nonnegative (H.localList d M q) (H.slotEntry v) := fun _ he =>
  Rat.mul_nonneg (h.local_rate_nn hm _ _ he) (ind_nonneg _)

theorem slot_lower (hl : q.Legal) (he : Adj (H.localGraph d M q t) A B)
    (hs : Cuts.Matrix q.kids (H.pairMass d M)) :
    t ≤ H.slotTotal d M q (A,B) := by
  obtain ⟨ha,hb,hn,hh⟩ := hs.heavy_iff.mp he
  rw [slot_total_eq hl ha hb hn]
  simpa only [pairMass,if_neg hn] using hh
end ConstrainedForest.Instance.TrailSystem
