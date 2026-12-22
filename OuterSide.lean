import PartialTable
/-! An ordinary source outside the requesting block has a child on which both cut colors are constant. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

open Paint
variable {colors₀ : Fin 2 → I.Cut} {r₁ r₂ w : Branch I.n} {y₀ y₁ : I.Vertex}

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

theorem disjoint_child (hr : r ∈ H.ordList L a) (hu : Upstream r A) :
    ∃ B ∈ r.kids, disj B A := by
  obtain ⟨B,hb,D,hd,hn,_⟩ := t.child_colors hr
  by_cases hs : disj B A
  · exact ⟨_,hb,hs⟩
  obtain ⟨x,hx⟩ := Classical.not_forall.mp hs
  have hv : B x=true := Classical.byContradiction fun hf => hx fun hy => False.elim (hf hy)
  have ht : A x=true := by
    cases he : A x with
    | false => exact False.elim (hx (fun _ => he))
    | true => rfl
  refine ⟨_,hd,fun z hz => Bool.eq_false_iff.mpr fun hh => ?_⟩
  exact hu _ _ ((t.ord_legal hr).owns_of hb hd hn hv hz) ht hh

theorem off_block (hv : v ∈ H.ordList L a) (ha : IsBlock H.P (H.sourceBook L a) B)
    (hc : straddles A (repEdge M S v)=true) (hd : disj B A) :
    Constant (verts B) (H.splitLabel d M L a S v) := by
  apply t.joined.constant ha (t.rep_mem hv)
  rintro ⟨hx,hz⟩
  exact (straddles_eq.mp hc) ((hd _ hx).trans (hd _ hz).symm)

include h in
theorem outer_solid (hr : r ∈ H.ordList L a) (hu : Upstream r A)
    (hv : v ∈ H.ordList L a) (hc : straddles A (repEdge M S v)=true)
    (hs : sub V A) (b : Bool) :
    H.sourcePaint d M L a (duo (wing H.P (H.splitLabel d M L a S v) b) V) r ≤ 0 := by
  obtain ⟨B,hb,hd⟩ := t.disjoint_child hr hu
  have hp := (ordinary_iff.mp hr).1
  have hf := t.off_block hv (.inr ⟨_,hp,hb⟩) hc hd
  have hm := sub_trans ((t.ord_legal hr).below _ hb) (t.joined.member _ hp).1
  apply Rat.not_lt.mp
  intro hh
  obtain ⟨x,y,hx,hy,hn⟩ := t.mixed_child h hr hb hh
  apply hn
  apply congrArg (fun p => (List.finRange 2).find? p)
  funext k
  have ht : k=0 ∨ k=1 := by omega
  rcases ht with rfl|rfl
  · rw [duo_left,wing,wing,hm _ hx,hm _ hy,hf _ (mem_verts.mpr hx) _ (mem_verts.mpr hy)]
  · exact (Bool.eq_false_iff.mpr fun h' =>
      Bool.noConfusion ((hd _ hx).symm.trans (hs _ h'))).trans
      (Bool.eq_false_iff.mpr fun h' => Bool.noConfusion ((hd _ hy).symm.trans (hs _ h'))).symm

end Sampled
end ConstrainedForest.Instance.TrailSystem
