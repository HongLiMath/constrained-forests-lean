import TwoCutZero
/-! The parts between three successive light cuts cannot have three different prefix colors. -/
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

omit w t h hi ht in
theorem three_intervals (hs : sub U V) (hk : sub V Y) :
    disj (diff V U) (diff Y V) ∧ cup (diff V U) (diff Y V)=diff Y U := by
  have hw : sub (diff V U) (diff Y U) := by
    intro i hh
    simp only [diff,Bool.and_eq_true] at hh ⊢
    exact ⟨hk _ hh.1,hh.2⟩
  rw [←nested hs hk]
  exact ⟨disj_symm (diff_disjoint _ _),diff_union hw⟩

theorem three_cut (hu : U ∈ H.allWings d M L a S A Q)
    (hv : V ∈ H.allWings d M L a S A Q) (hy : Y ∈ H.allWings d M L a S A Q)
    (hs : sub U V) (hk : sub V Y)
    (h0 : I.f (diff V U)=true) (h1 : I.f (diff Y V)=true) : I.f (diff Y U)=false := by
  obtain ⟨q,hq,b,he⟩ := flank_iff.mp hu
  obtain ⟨r,hr,c,hf⟩ := flank_iff.mp hv
  obtain ⟨v,hv',e,hg⟩ := flank_iff.mp hy
  have hw := w.subset (R:=[q,r,v]) (by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> assumption)
  have hU : U ∈ H.allWings d M L a S A [q,r,v] := flank_iff.mpr ⟨q,by simp,b,he⟩
  have hV : V ∈ H.allWings d M L a S A [q,r,v] := flank_iff.mpr ⟨r,by simp,c,hf⟩
  have hY : Y ∈ H.allWings d M L a S A [q,r,v] := flank_iff.mpr ⟨v,by simp,e,hg⟩
  have hm := hw.line t h
  have hz := Rat.le_of_lt trace_pos
  obtain ⟨hd,hc⟩ := three_intervals hs hk
  have hx := hw.union_zero t h hi ht (by simp) hd ((flank_code hV).differs (flank_code hU))
    ((flank_code hY).differs (flank_code hV)) h0 h1 (hm.pair_degree t h hi hz hU hV hs)
    (hm.pair_degree t h hi hz hV hY hk)
    (by rw [hc];exact hm.pair_degree t h hi hz hU hY (sub_trans hs hk))
  rwa [hc] at hx
#print axioms three_cut

end Lit
end ConstrainedForest.Instance.TrailSystem
