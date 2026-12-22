import ParentSlice
/-! Induction on the complete hierarchy. Every cut missed by the
selected forest has a zero terminal trace, provided it is constant at
each zero-distance tip. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
def FlatTips (u : Table I.n) (B X : I.Cut) :=
  ∀ x y, B x = true → B y = true → u x y = 0 → X x = X y
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}

variable {u : Table I.n} {B X : I.Cut} {L : Book I.n}
theorem history_slice (ht : Strata.History u B L)
    (hd : ∀ q ∈ L, ∃ Z, Detach xs q Z) (hu : Uncut xs X)
    (hf : FlatTips (I:=I) u B X) : ∃ b, Slice xs X B b := by
  induction ht with
  | leaf ha hz =>
    obtain ⟨a,ha⟩ := ha
    exact ⟨X a,Slice.uniform hu (fun i hi => hf i a hi ha (hz i a hi ha))⟩
  | @node q f hl _ _ ih =>
    obtain ⟨Z,hZ⟩ := hd q List.mem_cons_self
    apply hZ.parent hl
    intro A ha
    exact ih A ha
      (fun r hr => hd r (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨A,ha,hr⟩)))
      (fun x y hx hy => hf x y (hl.below A ha _ hx) (hl.below A ha _ hy))

theorem history_feasible (ht : Strata.History u B L)
    (hd : ∀ q ∈ L, ∃ Z, Detach xs q Z) (hu : Uncut xs X)
    (hf : FlatTips (I:=I) u B X) (hz : I.f B = false) : I.f (cap B X) = false := by
  obtain ⟨b,hb⟩ := history_slice ht hd hu hf
  simpa only [against_false] using I.proper.flip_slice (b:=false) hz hb.zero
namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn

theorem large_detach : Detach (H.largeLinks d M N) q (H.detachments d M N q) :=
  (h.release_selection hm hq hn).detach (h.forest_selection hm hq hn)
    (h.coarse.member _ hq).2.1 (fun _ hi => List.mem_flatMap.mpr ⟨_,hq,hi⟩)

omit hq in
theorem large_feasible (hz : I.f H.P = false) (hu : Uncut (H.largeLinks d M N) X)
    (hf : FlatTips (I:=I) (H.coarseBott d) H.P X) : I.f (cap H.P X) = false :=
  history_feasible h.coarse (fun _ hq => ⟨_,h.large_detach hm hq hn⟩) hu hf hz
end Placed
end ConstrainedForest.Instance.TrailSystem
