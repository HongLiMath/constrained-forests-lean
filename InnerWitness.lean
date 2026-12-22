import CycleWitnesses
/-! A purchase inside a block forces the entire common cycle class into that block. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def cycleKey (G : Graph I.Vertex) (r : Branch I.n) :=
  code (verts H.P) (H.sampleTree d M L a S) G (repEdge M S r)
def WitnessAt (G : Graph I.Vertex) (r : Branch I.n) (A : I.Cut) :=
  ∃ i ∈ G, A i.1=true ∧ A i.2=true ∧ straddles (H.splitLabel d M L a S r) i=true

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t

variable {G : Graph I.Vertex} {label : List Bool} {k₀ : Nat}

omit t in
theorem palette_of_classes (hp : ∀ label : List Bool, ∀ R : Book I.n, (∃ q, q ∈ R) →
    (∀ q ∈ R, q ∈ Q ∧ H.cycleKey d M L a S G q=label) →
    R.Pairwise (fun q r => ¬H.SamePrefix d M L a S q r) → R.length ≤ k₀) :
    AtMost (verts H.P) (H.sampleTree d M L a S) G (Q.map (repEdge M S)) H.need k₀ := by
  intro label D hd hh
  obtain ⟨R,hr,rfl⟩ := map_preimage (fun _ he => (hd _ he).1)
  rw [List.length_map]
  cases R with
  | nil => exact Nat.zero_le _
  | cons q R =>
    exact hp label (q::R) ⟨q,List.mem_cons_self⟩
      (fun r he => ⟨hr r he,(hd _ (List.mem_map.mpr ⟨_,he,rfl⟩)).2⟩)
      (List.pairwise_map.mp hh)

theorem forced_inside (hq : q ∈ H.ordList L a) (ha : IsBlock H.P (H.sourceBook L a) A)
    (hw : H.WitnessAt d M L a S G r A)
    (hc : H.cycleKey d M L a S G q=H.cycleKey d M L a S G r) : sub q.top A := by
  obtain ⟨i,hi,hx,hy,he⟩ := hw
  have hh := (code_iff.mp hc _ hi).trans he
  apply Classical.byContradiction
  intro hn
  have hz := t.away_constant hq ha hn _ (mem_verts.mpr hx) _ (mem_verts.mpr hy)
  exact bne_iff_ne.mp hh hz

theorem ancestors (hq : q ∈ H.ordList L a) (ha : IsBlock H.P (H.sourceBook L a) A)
    (hb : IsBlock H.P (H.sourceBook L a) B) (hs : sub q.top A) (ht : sub q.top B)
    (hm : ConstrainedForest.mass A ≤ ConstrainedForest.mass B) : sub A B := by
  apply order_mass _ hm
  rcases t.joined.block_order ha hb with hu|hu|hd
  · exact .inl hu
  · exact .inr hu
  obtain ⟨x,hx⟩ := (t.ord_legal hq).nonempty
  exact False.elim (Bool.noConfusion ((hd _ (hs x hx)).symm.trans (ht x hx)))

end Sampled
end ConstrainedForest.Instance.TrailSystem
