import CrossOrigin
/-! A single list of deletable ordinary edges pays all zero-cut claims. Parents may be used by their two children. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def freeList := (H.ordList L a).filter fun q => !H.need (H.splitLabel d M L a S q)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M)) (hn : ConvexRecovery N)
include t

omit t in
theorem free_iff : q ∈ H.freeList d M L a S ↔
    q ∈ H.ordList L a ∧ H.need (H.splitLabel d M L a S q)=false := by simp [freeList]

omit t in
theorem need_off (hs : sub U H.P) (hu : I.f U=false) : H.need U=false := by
  cases h1 : I.f H.P with
  | false => exact (need_fixed h1 hs).trans hu
  | true => simp [need,h1]

theorem free_subset : Subfamily (H.ordList L a) (H.freeList d M L a S) :=
  Subfamily.filtered t.ord_distinct _

theorem free_total (hd : Nonneg H.P d) (hf : H.TrailBound d)
    (hc : H.Compared d C F (H.twinZeros d M L a S)) :
    rs (H.freeList d M L a S) Branch.p ≤ H.baseGap d L a S C F :=
  t.save_zeros hd hf hc t.free_subset (fun _ hq => (free_iff.mp hq).2)

theorem pay_children {E : List (Rise I.n)} {f : Branch I.n → Rat}
    (hd : E.Nodup) (hr : InSet (H.ordList L a) R)
    (he : ∀ o ∈ E, o.parent ∈ R ∧ o.child ∈ o.parent.kids)
    (hf : Nonnegative R f) : rs E (fun o => f o.parent) ≤ 2*rs R f := by
  have hh : InSet (rises R) E := fun o ho => rises_iff.mpr (he o ho)
  apply Rat.le_trans (rs_included hd hh (fun _ ho => hf _ (rises_iff.mp ho).1))
  rw [rise_sum,←rs_smul]
  apply rs_mono
  intro r hv
  dsimp only
  rw [rs_const,t.ord_len (hr _ hv)]
  exact Rat.le_refl

theorem free_side (hq : q ∈ H.ordList L a) (hs : sub q.top A) (ha : sub A H.P)
    (he : I.f (wing A (H.splitLabel d M L a S q) b)=false)
    (hp : emptyPort (H.sampleTree d M L a S) A (wing A (H.splitLabel d M L a S q) b)=true) :
    q ∈ H.freeList d M L a S :=
  free_iff.mpr ⟨hq,(t.lift_shore hq hs hp).symm.trans (need_off (sub_trans (wing_sub _ _ _) ha) he)⟩

end Sampled
end ConstrainedForest.Instance.TrailSystem
