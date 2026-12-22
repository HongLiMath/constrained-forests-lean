import RecordFees
/-! If a binary increment is large despite a small minimum port, the representative hits the smaller side. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

def lighter (X : I.Cut) := if H.port d M o X false ≤ H.port d M o X true then false else true
def bargain := wing o.child (H.splitLabel d M L a S q)
  (H.lighter d M o (H.splitLabel d M L a S q))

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
theorem light_port (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (o : Rise I.n) (X : I.Cut) :
    H.port d M o X (H.lighter d M o X) = H.minPort d M o X := by
  unfold minPort least lighter
  split
  · rfl
  · rfl

theorem single_entry (hr : r ∈ H.ordList L a) (U : I.Cut) :
    hasEntry (S r) U = straddles U (repEdge M S r) := by
  obtain ⟨e,he⟩ := t.one (ordinary_iff.mp hr).1 (ordinary_iff.mp hr).2
  have hv : e ∈ S r := by rw [he];simp
  rw [hasEntry,he,List.any_cons,List.any_nil,Bool.or_false,t.across_graph
    (ordinary_iff.mp hr).1 hv U,t.sampled_rep hr hv]

theorem same_landing (hq : q ∈ H.ordList L a) (hr : r ∈ H.ordList L a)
    (ha : A ∈ r.kids) (hs : sub q.top A)
    (he : H.splitLabel d M L a S q (repEdge M S r).1=b) :
    hasEntry (S r) (wing A (H.splitLabel d M L a S q) b)=true := by
  rw [t.single_entry hr,straddles_eq]
  have hw := (t.both_ends hq hr ha hs).symm.trans he
  simpa [wing,he,hw] using straddles_eq.mp (t.parent_cross hr ha)

include h in
theorem veer_hits (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q)
    (hv : H.veer d M L a j q S o=true) :
    hasEntry (S o.parent) (H.bargain d M L a q S o)=true := by
  obtain ⟨hu,hm⟩ := veer_iff.mp hv
  obtain ⟨hp,_,hl⟩ := largeAt_iff.mp hu
  obtain ⟨hr,ha,hs⟩ := ascent_iff.mp ho
  have hb := ordinary_iff.mpr ⟨hr,hp⟩
  rw [t.binary_step h hq hb ha hs rfl] at hl
  have hw := (show ∀ x y z a : Rat, x+y ≤ x+z → a < y → a < z by intros;grind)
    _ _ _ _ hl hm
  apply t.same_landing hq hb ha hs
  have hx := light_port H d M o (H.splitLabel d M L a S q)
  by_cases he : H.splitLabel d M L a S q (repEdge M S o.parent).1 =
      H.lighter d M o (H.splitLabel d M L a S q)
  · exact he
  have ht : H.lighter d M o (H.splitLabel d M L a S q) =
      !(H.splitLabel d M L a S q (repEdge M S o.parent).1) := by
    exact (show ∀ x y : Bool, x≠y → y=(!x) by decide +kernel) _ _ he
  rw [ht] at hx
  exact False.elim (Rat.lt_irrefl (hx ▸ (show H.minPort d M o (H.splitLabel d M L a S q) <
    H.port d M o (H.splitLabel d M L a S q) (!(H.splitLabel d M L a S q
      (repEdge M S o.parent).1)) from hw)))

end Sampled
end ConstrainedForest.Instance.TrailSystem
