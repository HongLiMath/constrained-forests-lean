import AvoidScope
/-! Exterior contacts use a product of independent avoidance probabilities. A single local draw can contain many edges. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

abbrev BlendLaw (I : Instance) := Branch I.n → Law (List (Link I))
def seniors (A : I.Cut) := (H.sourceBook L a).filter (superior A)
def contact (R : Book I.n) (U : I.Cut) := R.any fun r => hasEntry (S r) U
def bypass (R : Book I.n) (U : I.Cut) (m : BlendLaw I) :=
  miss R (fun _ xs => hasEntry xs U) m
def visit (R : Book I.n) (U : I.Cut) (m : BlendLaw I) := 1 - bypass R U m
def flowIn (R : Book I.n) (U : I.Cut) (m : BlendLaw I) :=
  rs R (fun r => (m r).mean (fun xs => arrivals xs U))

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
theorem senior_iff : r ∈ H.seniors L a A ↔ r ∈ H.sourceBook L a ∧ superior A r=true :=
  List.mem_filter

omit t in
theorem senior_in : InSet (H.sourceBook L a) (H.seniors L a A) :=
  fun _ hr => (senior_iff.mp hr).1

theorem senior_simple (A : I.Cut) : (H.seniors L a A).Nodup := t.joined.unique.filter _

theorem exterior_visit (ha : IsBlock H.P (H.sourceBook L a) A) (hs : sub U A)
    (hx : emptyPort (H.sampleTree d M L a S) A U=false) :
    contact S (H.seniors L a A) U=true := by
  have he : ¬∀ i ∈ H.sampleTree d M L a S, lands A U (some i.1) (some i.2)=false := by
    rw [←emptyPort_lands hs,hx];simp
  obtain ⟨i,hi,hu⟩ := Classical.byContradiction (show (¬∃ i ∈ H.sampleTree d M L a S,
      lands A U (some i.1) (some i.2)=true) → False from fun hn =>
    he fun _ hi => Bool.eq_false_iff.mpr fun hu => hn ⟨_,hi,hu⟩)
  have hp := lands_iff.mp hu
  change A i.1=true ∧ U i.1=true ∧ A i.2=false ∨ A i.2=true ∧ U i.2=true ∧ A i.1=false at hp
  have ht : straddles A i=true ∧ straddles U i=true := by
    rw [straddles_eq,straddles_eq]
    have := hs i.1
    have := hs i.2
    grind
  obtain ⟨r,hr,e,he',hc,rfl⟩ := t.cross_origin ha hi ht.1
  apply List.any_eq_true.mpr
  exact ⟨r,senior_iff.mpr ⟨hr,t.superior_cross ha hr he' hc⟩,List.any_eq_true.mpr
    ⟨_,he',(t.across_graph hr he' U).trans ht.2⟩⟩

theorem no_contact (ha : IsBlock H.P (H.sourceBook L a) A) (hs : sub U A)
    (hx : contact S (H.seniors L a A) U=false) :
    emptyPort (H.sampleTree d M L a S) A U=true :=
  by
    cases he : emptyPort (H.sampleTree d M L a S) A U with
    | true => rfl
    | false => exact Bool.noConfusion (hx.symm.trans (t.exterior_visit ha hs he))

end Sampled
end ConstrainedForest.Instance.TrailSystem
