import SlotLaw
/-! A synchronized realization of a prescribed list of slots projects back to that exact list. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n)

def figure (G : FG.Graph I.Cut) (U : Position I) :=
  Law.realize (shape q.kids G U) (H.slotLaw d M q) (.access M.root)
def figureMass (G : FG.Graph I.Cut) (U : Position I) (i : Link I) :=
  rs (shape q.kids G U) (fun v => H.slotRate d M q v i)

variable {H d M q} {r : Branch I.n} {A B C : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {L : Book I.n} {U V : Position I}
    {G T : FG.Graph I.Cut} {v : FG.Edge I.Cut} {t p j w : Rat}
    {g : FG.Edge I.Cut → Link I} {xs : List (Link I)} 

structure Realized (q : Branch I.n) (T : FG.Graph I.Cut) (g : FG.Edge I.Cut → Link I) : Prop where
  ends : ∀ v ∈ T, v.1 ∈ q.kids ∧ v.2 ∈ q.kids ∧ v.1 ≠ v.2
  fits : ∀ v ∈ T, (g v).across v.1 = true ∧ (g v).across v.2 = true

theorem Realized.lift (h : Realized q T g) (hj : Joins V T) :
    Joins V (kidGraph V (T.map g)) := by
  apply hj.add_edges
  intro A ha B hb he
  apply kid_adj.mpr
  refine ⟨ha,hb,?_⟩
  rcases he with he|he
  · exact ⟨(h.ends _ he).2.2,_,List.mem_map.mpr ⟨_,he,rfl⟩,h.fits _ he⟩
  · exact ⟨Ne.symm (h.ends _ he).2.2,_,List.mem_map.mpr ⟨_,he,rfl⟩,(h.fits _ he).symm⟩

theorem Realized.tail (h : Realized q T g) : Realized q T.tail g :=
  ⟨fun _ he => h.ends _ (List.mem_of_mem_tail he),fun _ he => h.fits _ (List.mem_of_mem_tail he)⟩

namespace Supply
variable (u : H.Supply d M q t G) (hp : Pendant q.kids G U)
include u hp

theorem projected {i : ConstrainedForest.Outcome (List (Link I))} (hi : i ∈ H.figure d M q G U) :
    ∃ g, Realized q (shape q.kids G U) g ∧ i.val=(shape q.kids G U).map g ∧
      InSet (H.localList d M q) i.val := by
  have hv : ∀ v ∈ shape q.kids G U, (H.slotLaw d M q v).Valid :=
    fun _ he => u.valid (hp.shape_edge _ he)
  obtain ⟨f,hf,ha⟩ := Law.realize_support hv hi
  have h1 : ∀ v ∈ shape q.kids G U,
      f v ∈ H.localList d M q ∧ fitsSlot v (f v)=true := by
    intro v he
    obtain ⟨i,hi,hh⟩ := ha v he
    obtain ⟨h1,h2,_⟩ := Law.proportional_mem.mp hi
    rw [hh]
    refine ⟨h1,?_⟩
    cases hx : fitsSlot v i.val with
    | true => rfl
    | false =>
      simp [slotEntry,hx] at h2
  refine ⟨f,⟨?_,?_⟩,hf,?_⟩
  · intro v he
    obtain ⟨h1,h2,h3,_⟩ := u.slot _ _ (hp.shape_edge _ he)
    exact ⟨h1,h2,h3⟩
  · intro v he
    obtain ⟨ha,hb,hc,_⟩ := u.slot _ _ (hp.shape_edge _ he)
    exact fits_across u.legal ha hb hc (h1 _ he).2
  · rw [hf]
    intro e he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    exact (h1 _ hv).1
end Supply
end ConstrainedForest.Instance.TrailSystem
