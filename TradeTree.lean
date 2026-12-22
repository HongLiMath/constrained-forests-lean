import RepairedEdges
/-! The auxiliary tree replaces exactly the representatives used in the executed operations. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open BSet Planar Strata Kruskal Off FG Law
variable {I : Instance} {α : Type}

namespace Trades
variable {H : I.TrailSystem} {d : Table I.n} {M : Engine I} {L : Book I.n} {a : I.Cut → Bool}
    {j : Nat} {q r v w : Branch I.n} {S : Choice I} {s : I.Site} {W C F T : Rat}
    {A : Trades I α} {i k l : α} {m : Move I} {g : α → Option (Move I)}
    {e f : Edge I.Vertex} {X U V Y Z : I.Cut} {ρ : Rat}

open Sampled
variable [DecidableEq α] {G : Graph I.Vertex}

def mainAt (A : Trades I α) (M : Engine I) (S : Choice I) (g : α → Option (Move I)) (q : Branch I.n) :=
  match (A.active g).find? (fun i => decide (q ∈ A.used i)) with
  | none => repEdge M S q
  | some i => (A.pick g i).main q

structure Assembled (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (L : Book I.n)
    (a : I.Cut → Bool) (S : Choice I) (A : Trades I α) (g : α → Option (Move I))
    (G : Graph I.Vertex) : Prop where
  tree : FG.Tree (verts H.P) G
  stays : ∀ q ∈ H.ordList L a, q ∉ A.changed g → repEdge M S q ∈ G
  all : ∀ e ∈ G, (e ∈ H.sampleTree d M L a S ∧ e ∉ (A.changed g).map (repEdge M S)) ∨
    ∃ i ∈ A.active g, ∃ r ∈ A.used i, e=(A.pick g i).main r

variable (t : H.Sampled d M L a W S) (c : Correct H d M L a S A)
    (hd : Law.Draw A.slots (fun i => Law.thin ρ (A.law i)) g) (b : Assembled H d M L a S A g G)
include c hd

omit c hd in
theorem main_on (hi : i ∈ A.active g) (hq : q ∈ A.used i) :
    A.mainAt M S g q=(A.pick g i).main q := by
  unfold mainAt
  cases he : (A.active g).find? (fun k => decide (q ∈ A.used k)) with
  | none =>
    have hn := List.find?_eq_none.mp he _ hi
    exact False.elim (hn (decide_eq_true hq))
  | some k =>
    have hk := List.mem_of_find?_eq_some he
    have ht := List.find?_some he
    have hh : q ∈ A.used k := of_decide_eq_true ht
    rw [active_unique hk hi hh hq]

theorem picked_change (hi : i ∈ A.active g) : Change H d A i (A.pick g i) :=
  c.changes i (active_in hi) _ (chosen_ok hd hi)

theorem picked_protected (hi : i ∈ A.slots) (hq : q ∈ A.contest.saved g i) :
    Protected H d M L a S A i (A.pick g i) q :=
  c.protects i hi _ (chosen_ok hd (saved_by hi hq).1) _ (saved_by hi hq).2

include t in
theorem assemble : ∃ G, Assembled H d M L a S A g G := by
  have hs := c.toOrganization.rotated g
  refine ⟨frame (H.coarseBott d) H.P (H.sourceBook L a)
    (repair M S (A.changed g) (A.mainAt M S g)),new_tree t hs ?_,fun _ hq hn =>
      preserved t hq hn,?_⟩
  · intro r hr
    obtain ⟨i,hi,hq⟩ := List.mem_flatMap.mp hr
    rw [main_on hi hq]
    exact (picked_change c hd hi).valid _ hq
  intro e he
  rcases old_or_new t hs he with hm|⟨r,hr,rfl⟩
  · exact .inl hm
  obtain ⟨i,hi,hq⟩ := List.mem_flatMap.mp hr
  exact .inr ⟨i,hi,_,hq,main_on hi hq⟩

end Trades
end ConstrainedForest.Instance.TrailSystem
