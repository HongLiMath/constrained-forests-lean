import ServicePair
/-! No endpoint of a representative can be attached to two distinct requests of that group. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

open Paint
variable {colors₀ : Fin 2 → I.Cut} {r₁ r₂ w : Branch I.n} {y₀ y₁ : I.Vertex}

open Trades
variable {E E' : List (Rise I.n)} {m : Move I} {h₁ h₂ : Link I}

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
include t h hi

theorem different_ends (hj : j ∈ levels) (ho : o ∈ H.keptPosts d M L a j S)
    (hd : o' ∈ H.keptPosts d M L a j S) (hp : H.Partners d M L a j o r v)
    (hp' : H.Partners d M L a j o' r w) (hn : o'≠o) :
    o.child (repEdge M S r).1≠o'.child (repEdge M S r).1 := by
  have hs := t.blocks_separate h hi hj (retained_post ho) (retained_post hd) hp hp' hn
  have hu := straddles_eq.mp (t.serving_cross ho hp)
  have hv := straddles_eq.mp (t.serving_cross hd hp')
  have h1 := hs (repEdge M S r).1
  have h2 := hs (repEdge M S r).2
  cases hx : o.child (repEdge M S r).1 <;> cases hz : o.child (repEdge M S r).2 <;> grind

theorem mail_length (hj : j ∈ levels) (hs : Subfamily (H.keptPosts d M L a j S) E)
    (r : Branch I.n) : (H.mail d M L a j E r).length ≤ 2 := by
  let f := fun o : Rise I.n => o.child (repEdge M S r).1
  have hd : (H.mail d M L a j E r).Nodup := hs.unique.filter _
  have hm : ((H.mail d M L a j E r).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply hd.imp_of_mem
    intro o o' ho hd hn
    obtain ⟨he,hp⟩ := mail_iff.mp ho
    obtain ⟨he',hp'⟩ := mail_iff.mp hd
    have hu := hs.incl _ he
    have hv := hs.incl _ he'
    exact t.different_ends h hi hj hu hv ((served hu).mp hp) ((served hv).mp hp') (Ne.symm hn)
  have hx := nodup_size (ys:=[true,false]) hm (fun b _ => by cases b <;> simp)
  rwa [List.length_map] at hx

theorem opposite_children (hj : j ∈ levels) (ho : o ∈ H.keptPosts d M L a j S)
    (hd : o' ∈ H.keptPosts d M L a j S) (hp : H.Partners d M L a j o r v)
    (hp' : H.Partners d M L a j o' r w) (hn : o'≠o) (hu : U ∈ r.kids) (_hv : V ∈ r.kids)
    (ha : sub o.child U) (hb : sub o'.child V) : U≠V := by
  have hm := t.different_ends h hi hj ho hd hp hp' hn
  have ht := (serving_ord ho hp).1
  have he : U (repEdge M S r).1 ≠ U (repEdge M S r).2 :=
    binary_port (t.ord_legal ht) (t.ord_len ht) hu (t.rep_owner ht)
  rintro rfl
  have h1 := straddles_eq.mp (t.serving_cross ho hp)
  have h2 := straddles_eq.mp (t.serving_cross hd hp')
  have h3 := ha (repEdge M S r).1
  have h4 := ha (repEdge M S r).2
  have h5 := hb (repEdge M S r).1
  have h6 := hb (repEdge M S r).2
  cases hx : o.child (repEdge M S r).1 <;> cases hz : o.child (repEdge M S r).2 <;> grind

end Sampled
end ConstrainedForest.Instance.TrailSystem
