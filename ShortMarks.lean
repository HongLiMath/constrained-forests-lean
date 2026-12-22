import LocalBackup
/-! Marks in an uncombined child use the original tree and ignore splits already hit by the backup purchase. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def shortMarks (D A : I.Cut) := (H.ordList L a).filter fun v =>
  coveredBy v.top A && decide (H.plainTrace d M L a S v A ≤ traceLimit) &&
    !(H.allBackups d M L a).any (fun i => D i.1 && D i.2 && straddles (H.splitLabel d M L a S v) i)
def shortWalks (r : Branch I.n) (A : I.Cut) :=
  keepHops d r A (H.splitLabel d M L a S) (H.shortMarks d M L a S r.top A)
def atKid (r : Branch I.n) (A : I.Cut) := (H.shortWalks d M L a S r A).flatMap Hop.path
def atHidden (r : Branch I.n) := r.kids.flatMap (H.atKid d M L a S r)
def shortGraph := (hiddenBook L a).flatMap (H.atHidden d M L a S)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

open Prepared
variable {G : Graph I.Vertex}

omit t h in
theorem mark_iff : q ∈ H.shortMarks d M L a S D A ↔
    q ∈ H.ordList L a ∧ sub q.top A ∧ H.plainTrace d M L a S q A ≤ traceLimit ∧
      ¬H.WitnessAt d M L a S (H.allBackups d M L a) q D := by
  simp only [shortMarks,List.mem_filter,Bool.and_eq_true,covered_iff,
    decide_eq_true_iff,WitnessAt,and_assoc,Bool.not_eq_true',Bool.eq_false_iff, ne_eq,
    List.any_eq_true]

theorem marks_other (hr : r ∈ L) (ha : A ∈ r.kids) (hb : B ∈ r.kids) (hn : B≠A)
    (hq : q ∈ H.shortMarks d M L a S r.top A) :
    Constant (verts B) (H.splitLabel d M L a S q) := by
  obtain ⟨ho,hs,_,hm⟩ := mark_iff.mp hq
  apply t.flat_inside h ho hm (.inr ⟨_,hr,hb⟩) ((t.prepared.history.member _ hr).2.1.below _ hb)
  intro ht
  obtain ⟨x,hx⟩ := (t.ord_legal ho).nonempty
  exact hn ((t.prepared.history.member _ hr).2.1.separate B hb A ha x (ht _ hx) (hs _ hx))

theorem project_marks (hr : r ∈ hiddenBook L a) (ha : A ∈ r.kids) :
    Strata.Projection r A (H.backupEdges d M r)
      (H.splitLabel d M L a S) (H.shortMarks d M L a S r.top A) := by
  have hr' := (hidden_iff.mp hr).1
  have hg := t.prepared.backup_connector h hr'
  constructor
  intro x hx hn
  apply hg.anchor_match (t.prepared.history.member _ hr').2.1 ha _ _ hx hn
  · intro q hq i hi
    obtain ⟨hx,hy⟩ := hg.supports _ hi
    exact missed_at_iff.mp (mark_iff.mp hq).2.2.2 _ (List.mem_flatMap.mpr ⟨_,hr,hi⟩)
      (mem_verts.mp hx) (mem_verts.mp hy)
  exact fun _ hb hd _ hq => t.marks_other h hr' ha hb hd hq

end Sampled
end ConstrainedForest.Instance.TrailSystem
