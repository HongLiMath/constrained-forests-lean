import SubtreeBill
/-! Each tracking table is assigned to the source of its anchors, and lies wholly inside its top. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

def atSource := (H.groups d).filter fun k => decide (locate (H.sourceBook L a) k=some q)
def regCharge (X : I.Cut) (r : Branch I.n) :=
  if sourceFlag L a r.top then 0 else rs (H.atSource d L a r)
    (fun k => loadOn (H.tracker d M k) X)
def recordedCut (A X : I.Cut) :=
  branchSum (H.sourceBook L a) A (H.regCharge d M L a X)
def augTrace (q : Branch I.n) (A : I.Cut) :=
  H.plainTrace d M L a S q A + H.recordedCut d M L a A (H.splitLabel d M L a S q)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {j' : Key I}

theorem atSource_iff : j' ∈ H.atSource d L a q ↔
    j' ∈ H.groups d ∧ locate (H.sourceBook L a) j'=some q := by
  simp only [atSource,List.mem_filter,decide_eq_true_iff]

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s)
include g h
theorem atSource_split (hj : j' ∈ H.atSource d L a q) :
    H.SplitAt d j' q := by
  obtain ⟨hk,he⟩ := atSource_iff.mp hj
  obtain ⟨r,_,hr,hs⟩ := g.group_source h.placed.toPriced hk
  obtain rfl := Option.some.inj (hr.symm.trans he)
  exact hs

theorem table_sites (hj : j' ∈ H.atSource d L a q) :
    sub (H.sites d j') q.top := by
  intro x hx
  obtain ⟨k,hk,he,he'⟩ := sites_iff.mp hx
  have hr := h.placed.key_sides (atSource_iff.mp hj).1 (start_key hk) he false
  have hs := g.atSource_split h hj
  have ht : q.owns (some k.1) (some k.2)=true := by
    rcases hr with ht|ht
    · exact hs false k.1 k.2 ht.1 ht.2
    · exact hs true k.1 k.2 ht.2 ht.1
  have hu := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ht).1
  rcases he' with rfl|rfl
  · exact hu.1
  · exact hu.2

theorem table_legal (hj : j' ∈ H.atSource d L a q) :
    legal q.top (H.tracker d M j') :=
  (h.placed.track_valid h.ready (atSource_iff.mp hj).1).widen (g.table_sites h hj)

theorem table_nonnegative (X : I.Cut) :
    Nonnegative (H.sourceBook L a) (H.regCharge d M L a X) := by
  intro q _
  unfold regCharge
  split
  · exact Rat.le_refl
  · exact rs_nonneg fun _ hj => (g.table_legal h hj).load X
end Prepared
end ConstrainedForest.Instance.TrailSystem
