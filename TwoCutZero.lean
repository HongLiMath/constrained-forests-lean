import LitUnion
/-! A single cut with two nonzero sides forces a zero block. Two nested nonzero shores enclose a zero set. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {Q R : Book I.n}

open Sampled
namespace Lit
variable (w : H.Lit d M L a S A Q) (t : H.Sampled d M L a W S)
    (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T) (ht : I.Tested s.y (H.inkRows d M))
include w t h hi ht

theorem one_cut (hq : q ∈ Q) (b : Bool)
    (hu : I.f (wing A (H.splitLabel d M L a S q) b)=true)
    (hv : I.f (wing A (H.splitLabel d M L a S q) (!b))=true) : I.f A=false := by
  have hw := w.subset (R:=[q]) fun r hr => (List.mem_singleton.mp hr).symm ▸ hq
  have hm := hw.line t h
  have hh (c : Bool) : wing A (H.splitLabel d M L a S q) c ∈ H.allWings d M L a S A [q] :=
    flank_iff.mpr ⟨_,List.mem_cons_self,c,rfl⟩
  have hz := Rat.le_of_lt trace_pos
  have hb := t.contains_bar h hi (w.valid _ hq).1 w.block (w.valid _ hq).2.1
  have he := hw.union_zero t h hi ht (by simp) (wing_disj _ _ b)
    (flank_code (hh b)) (flank_code (hh (!b))) hu hv (hm.end_degree t h hi hz (hh b))
      (hm.end_degree t h hi hz (hh (!b))) (by
        rw [wing_union]
        exact (show ∀ x u t : Rat, x ≤ 2+u → 0 ≤ u → 0 ≤ t → x ≤ 2+4*t+5*u by
          intros;grind) _ _ _ hb (up_nn _) hz)
  rwa [wing_union] at he

theorem two_cut (hu : U ∈ H.allWings d M L a S A Q)
    (hv : V ∈ H.allWings d M L a S A Q) (hs : sub U V)
    (h0 : I.f U=true) (h1 : I.f V=true) : I.f (diff V U)=false := by
  obtain ⟨q,hq,b,he⟩ := flank_iff.mp hu
  obtain ⟨r,hr,c,hf⟩ := flank_iff.mp hv
  have hw := w.subset (R:=[q,r]) (by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> assumption)
  have hU : U ∈ H.allWings d M L a S A [q,r] := flank_iff.mpr ⟨_,List.mem_cons_self,b,he⟩
  have hV : V ∈ H.allWings d M L a S A [q,r] := flank_iff.mpr ⟨r,by simp,c,hf⟩
  have hm := hw.line t h
  have hz := Rat.le_of_lt trace_pos
  apply Bool.eq_false_iff.mpr
  intro hx
  have hy := hw.union_zero t h hi ht (by simp) (disj_symm (diff_disjoint V U)) (flank_code hU)
    ((flank_code hV).differs (flank_code hU)) h0 hx (hm.end_degree t h hi hz hU)
    (hm.pair_degree t h hi hz hU hV hs) (by rw [diff_union hs];exact hm.end_degree t h hi hz hV)
  rw [diff_union hs,h1] at hy
  contradiction
#print axioms one_cut
#print axioms two_cut

end Lit
end ConstrainedForest.Instance.TrailSystem
