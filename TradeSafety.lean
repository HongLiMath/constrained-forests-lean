import TradeBridges
/-! Link the local tests of one operation to the simultaneous-deletion criterion. -/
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

variable (t : H.Sampled d M L a W S) (c : Correct H d M L a S A)
    (hd : Law.Draw A.slots (fun i => Law.thin ρ (A.law i)) g) (b : Assembled H d M L a S A g G)
include c hd b

theorem deletable (he : e ∈ (A.removed g).map (repEdge M S)) :
    Exchange.Removable (verts H.P) G ((A.removed g).map (repEdge M S))
      (Stable (A.extras g)) H.need e := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  obtain ⟨i,hi,hq⟩ := List.mem_flatMap.mp hq
  refine ⟨_,saved_bridge c hd b hi hq,?_⟩
  rcases (picked_protected c hd hi hq).pair with ⟨hh,hf⟩|⟨e,he,h₁,h₂,hs,hp⟩
  · exact .inl ⟨silent_all hi hq hh,hf⟩
  have ha := (saved_by hi hq).1
  have he' : e ∈ A.extras g := List.mem_flatMap.mpr ⟨i,ha,he⟩
  refine .inr ⟨e.1,mem_verts.mpr h₁,e.2,mem_verts.mpr h₂,straddles_eq.mp hs,
    fun _ h' => h' _ he',?_⟩
  intro f hf _
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
  obtain ⟨k,hk,hr⟩ := List.mem_flatMap.mp hr
  refine ⟨_,saved_bridge c hd b hk hr,?_⟩
  intro hx
  have heq : i=k := Classical.byContradiction fun hn => hx (silent hk hr ha hn _ he)
  subst k
  have ht := hp r (saved_by hi hr).2 (straddles_eq.mpr hx)
  exact ⟨silent_pair hi hq hr ht.1,ht.2⟩

omit c hd b [DecidableEq α] in
theorem stable_closed (G : Graph I.Vertex) : Exchange.Closed (Stable G) := by
  constructor
  · intro X hx i hi;rw [compl,compl,hx _ hi]
  · intro X Y hx hy i hi;rw [diff,diff,hx _ hi,hy _ hi]

theorem safe (hx : Stable (A.extras g) X)
    (ho : ∀ i ∈ G, X i.1≠X i.2 → i ∈ (A.removed g).map (repEdge M S)) :
    H.need X=false :=
  Exchange.simultaneous b.tree H.need_local (stable_closed _) (fun _ hi =>
    deletable c hd b hi) hx ho
#print axioms safe

end Trades
end ConstrainedForest.Instance.TrailSystem
