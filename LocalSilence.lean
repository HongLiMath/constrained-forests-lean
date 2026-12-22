import ShortPrice
/-! If a region has no local witness, every available short walk agrees on each marked split. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def localBuys := H.allBackups d M L a ++ H.shortGraph d M L a S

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
variable {w : Hop I.n} {y' x' z' : I.Vertex} {l' j' : Key I}

omit t h in
theorem local_silent (hm : ¬H.WitnessAt d M L a S (H.localBuys d M L a S) q D)
    (hs : sub A D) :
    ¬H.WitnessAt d M L a S (H.allBackups d M L a) q A := by
  rintro ⟨i,hi,hx,hy,he⟩
  exact hm ⟨_,List.mem_append_left _ hi,hs _ hx,hs _ hy,he⟩

omit t h in
theorem walk_silent (hm : ¬H.WitnessAt d M L a S (H.localBuys d M L a S) q D)
    (hr : r ∈ hiddenBook L a) (hs : sub r.top D) (ha : A ∈ r.kids)
    (hq : q ∈ H.shortMarks d M L a S r.top A) (hw : w ∈ options d r A) :
    w.stays (H.splitLabel d M L a S q) := by
  apply (w.misses _).mp
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨u,hu,he⟩ := ShortCover.chosen_hits (p:=hopHits (H.splitLabel d M L a S)) hq hw he
  obtain ⟨i,hi,hc⟩ := (u.meets _).mp he
  have hi' : i ∈ H.atHidden d M L a S r :=
    List.mem_flatMap.mpr ⟨_,ha,List.mem_flatMap.mpr ⟨_,hu,hi⟩⟩
  obtain ⟨hx,hy,_⟩ := short_info hi'
  exact hm ⟨_,List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,hr,hi'⟩),hs _ hx,hs _ hy,hc⟩

theorem outside_silent (hm : ¬H.WitnessAt d M L a S (H.localBuys d M L a S) q D)
    (hr : r ∈ hiddenBook L a) (hs : sub r.top D) (ha : A ∈ r.kids)
    (hq : q ∈ H.shortMarks d M L a S r.top A)
    (hx : r.top x=true) (hz : r.top z=true) (hn : A z=false) (hp : d x z ≤ 10*r.p) :
    H.splitLabel d M L a S q x=H.splitLabel d M L a S q z := by
  obtain ⟨hu,_,hv⟩ := t.prepared.history.member _ (hidden_iff.mp hr).1
  have hd : d z z ≤ 10*r.p := by
    rw [h.placed.diag _ (h.placed.contained _ (hu _ hz))]
    exact Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt hv.pos)
  exact (walk_silent (w:=⟨x,z,z⟩) hm hr hs ha hq
    (options_iff.mpr ⟨hx,hz,hz,hn,hp,hd⟩)).1

end Sampled
end ConstrainedForest.Instance.TrailSystem
