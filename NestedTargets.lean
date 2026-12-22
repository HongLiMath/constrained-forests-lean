import BinaryTargets
/-! For fixed child, the marked occurrences form a nested family in the parent inventory. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

omit t h in
theorem port_inclusion (hl : r.Legal) (hk : r.kids.length=2) (ha : A ∈ r.kids)
    (hs : sub U V) (ht : sub V A)
    (he : e.localAt r=true) (hp : e.across U=true) : e.across V=true := by
  have hh := binary_port hl hk ha (p:=e.src) (l:=e.dst) he
  have hf := up_sub hs e.src
  have hg := up_sub hs e.dst
  have hx := up_sub ht e.src
  have hy := up_sub ht e.dst
  simp only [Link.across,bne_iff_ne] at hp ⊢
  cases hu : up U e.src <;> cases hv : up U e.dst <;> grind

theorem target_cross (ho : o ∈ rises (H.sourceBook L a))
    (hq : q ∈ H.targets d M L a S o) (he : e ∈ H.localList d M o.parent) :
    H.aimBit d M L a S o q e=e.across (H.splitLabel d M L a S q) :=
  (t.opposite_link (targeted_iff.mp hq).1 (t.target_low h ho hq).1 (rises_iff.mp ho).2
    (targeted_iff.mp hq).2.1 rfl (p:=e.src) (l:=e.dst) (List.mem_filter.mp he).2).symm

include hi
theorem target_nested (ho : o ∈ rises (H.sourceBook L a)) :
    PrefixLaw.Nested (H.localList d M o.parent) (H.aimBit d M L a S o) (H.targets d M L a S o) := by
  intro q hq r hr
  have hb := (t.target_low h ho hq).1
  have hl := t.ord_legal hb
  have hk := t.ord_len hb
  have ha := (rises_iff.mp ho).2
  rcases t.target_order h hi ho hq hr with hs|hs
  · exact .inl fun _ he => port_inclusion hl hk ha hs (wing_sub _ _ _) (List.mem_filter.mp he).2
  exact .inr fun _ he => port_inclusion hl hk ha hs (wing_sub _ _ _) (List.mem_filter.mp he).2
#print axioms target_nested

end Sampled
end ConstrainedForest.Instance.TrailSystem
