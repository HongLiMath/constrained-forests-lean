import TradeSafety
/-! The algorithm keeps only the old, unreplaced edges and installs all paid roads. No search for an auxiliary tree is needed. -/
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

def oldPart (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (L : Book I.n)
    (a : I.Cut → Bool) (S : Choice I) (A : Trades I α) (g : α → Option (Move I)) :=
  Restore.remaining (H.sampleTree d M L a S) ((A.eraseList g).map (repEdge M S))
def Assessed (H : I.TrailSystem) (d : Table I.n) (C F : Rat) (G T : Graph I.Vertex) :=
  Supported (verts H.P) G → Supported (verts H.K) T →
    (∀ X, Stable G X → Stable T X → H.need X=false) →
      F ≤ C+rs G (H.roadFee d)+rs T (actualFee d)

variable (t : H.Sampled d M L a W S) (c : Correct H d M L a S A)
    (hd : Law.Draw A.slots (fun i => Law.thin ρ (A.law i)) g) (b : Assembled H d M L a S A g G)
include c hd

omit c hd in
theorem old_support (t : H.Sampled d M L a W S) (g : α → Option (Move I)) :
    Supported (verts H.P) (oldPart H d M L a S A g) :=
  t.tree.support.mono (fun _ hi => (List.mem_filter.mp hi).1)

theorem paid_support : Supported (verts H.K) (A.paid g) := by
  intro e he
  obtain ⟨i,hi,hh⟩ := List.mem_flatMap.mp he
  exact (picked_change c hd hi).actual _ hh

theorem extras_stable (hx : Stable (A.paid g) X) : Stable (A.extras g) X := by
  intro e he
  obtain ⟨i,hi,hh⟩ := List.mem_flatMap.mp he
  have hs : Stable (A.pick g i).roads X :=
    hx.subset fun _ h' => List.mem_flatMap.mpr ⟨i,hi,h'⟩
  exact change_extras (picked_change c hd hi) hs e hh

include b in
theorem surviving_changes (hx : Stable (A.paid g) X) (ho : Stable (oldPart H d M L a S A g) X)
    (he : e ∈ G) (hn : X e.1≠X e.2) : e ∈ (A.removed g).map (repEdge M S) := by
  rcases b.all _ he with ⟨ht,hf⟩|⟨i,hi,r,hr,rfl⟩
  · apply Classical.byContradiction
    intro hh
    apply hn
    apply ho
    exact List.mem_filter.mpr ⟨ht,by simp [eraseList,hf,hh]⟩
  have hs : Stable (A.pick g i).roads X :=
    hx.subset fun _ h' => List.mem_flatMap.mpr ⟨i,hi,h'⟩
  exact False.elim (hn (change_primary (picked_change c hd hi) hs hr))

include t in
theorem resulting (ho : Stable (oldPart H d M L a S A g) X)
    (hx : Stable (A.paid g) X) : H.need X=false := by
  obtain ⟨G,hb⟩ := assemble t c hd
  exact safe c hd hb (extras_stable c hd hx) fun _ he hn =>
    surviving_changes c hd hb hx ho he hn
#print axioms resulting

end Trades
end ConstrainedForest.Instance.TrailSystem
