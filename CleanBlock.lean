import MiddleCharge
/-! The cleanliness test is an endpoint test, also when the set of eligible edges is empty. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

def emptyPort (G : Graph I.Vertex) (A U : I.Cut) :=
  G.all fun i => (A i.1 && A i.2) || (!U i.1 && !U i.2)
def cleanBlock (A : I.Cut) (Q : Book I.n) :=
  emptyPort (H.sampleTree d M L a S) A (H.midLane d M L a S A Q)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {Q R : Book I.n}

variable {G : Graph I.Vertex}
theorem emptyPort_iff : emptyPort G A U=true ↔
    ∀ i ∈ G, ¬(A i.1=true ∧ A i.2=true) → U i.1=false ∧ U i.2=false := by
  simp only [emptyPort,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · intro h i hi hn;exact (h i hi).resolve_left hn
  · intro h i hi
    by_cases he : A i.1=true ∧ A i.2=true
    · exact .inl he
    · exact .inr (h i hi he)

theorem emptyPort_sub (hp : emptyPort G A U=true) (hs : sub V U) :
    emptyPort G A V=true := by
  apply emptyPort_iff.mpr
  intro i hi he
  obtain ⟨hx,hy⟩ := emptyPort_iff.mp hp _ hi he
  exact ⟨Bool.eq_false_iff.mpr (fun hv => Bool.noConfusion (hx.symm.trans (hs _ hv))),
    Bool.eq_false_iff.mpr (fun hv => Bool.noConfusion (hy.symm.trans (hs _ hv)))⟩
theorem emptyPort_root (hs : Supported (verts A) G) (U : I.Cut) :
    emptyPort G A U=true :=
  emptyPort_iff.mpr fun i hi he => False.elim (he ⟨mem_verts.mp (hs i hi).1,mem_verts.mp (hs i hi).2⟩)

theorem emptyPort_edge (hs : sub U A) (i : Edge I.Vertex) :
    ((A i.1 && A i.2) || (!U i.1 && !U i.2)) =
      !lands A U (some i.1) (some i.2) := by
  have hh := hs i.1
  have hk := hs i.2
  simp only [lands,up]
  cases hx : A i.1 <;> cases hy : A i.2 <;> cases hu : U i.1 <;> cases hv : U i.2 <;>
    first | rfl | grind

theorem emptyPort_lands (hs : sub U A) : emptyPort G A U=true ↔
    ∀ i ∈ G, lands A U (some i.1) (some i.2)=false := by
  simp only [emptyPort,List.all_eq_true,emptyPort_edge hs,Bool.not_eq_true']
end ConstrainedForest.Instance.TrailSystem
