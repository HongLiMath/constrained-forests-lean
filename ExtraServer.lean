import FarBound
/-! Adding a fresh server to the team adds exactly its own edge and its posted price. -/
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

variable {π : Edge I.Vertex → Bool} {B₁ B₂ B₃ B₄ : Bid I} {m₁ m₂ : Law (Bid I)}

variable {σ σ' : Rise I.n → Bool} {U₀ V₀ : Bool → I.Cut}

variable {A₁ : Trades I (Branch I.n)} {op : Law (Move I)} {δ : Bool} {o₁ o₂ : Rise I.n}

variable {θ : Branch I.n → Rise I.n → Bool} {Ω : Branch I.n → Law (Move I)}

variable {ν : Law (Move I)} {P₀ : Move I → Bool}

def enroll (v : Branch I.n) (B : Bid I) (m : Move I) : Move I where
  main := fun w => if w=v then B.edge else m.main w
  roads := B.edge :: m.roads
  debit := B.excess+m.debit
  extra := m.extra

structure Register (v : Branch I.n) (R Q : Book I.n) : Prop where
  fresh : v ∉ R
  entry : ∀ w, w ∈ Q ↔ w=v ∨ w ∈ R
  sum : ∀ p, rs Q p=p v+rs R p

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
theorem register_tail (hd : v ∉ r::R) : Register (I:=I) v (r::R) (r::v::R) := by
  refine ⟨hd,fun a => by simp [or_left_comm],?_⟩
  intro p
  rw [rs_cons,rs_cons,rs_cons]
  exact (show ∀ x y z : Rat, x+(y+z)=y+(x+z) by intros;grind) _ _ _

omit t in
theorem extra_main (hd : Register (I:=I) v R Q) {i : Edge I.Vertex}
    (he : i ∈ Q.map (enroll v B₁ m).main) : i=B₁.edge ∨ i ∈ R.map m.main := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp he
  rcases (hd.entry w).mp hw with rfl|hg
  · exact .inl (if_pos rfl)
  have hn : w≠v := fun h => hd.fresh (h ▸ hg)
  exact .inr (List.mem_map.mpr ⟨_,hg,(if_neg hn).symm⟩)

omit t in
theorem extra_edges (hd : Register (I:=I) v R Q)
    (he : i ∈ tentative Q (enroll v B₁ m)) : i=B₁.edge ∨ i ∈ tentative R m := by
  rcases List.mem_append.mp he with hx|hx
  · rcases extra_main hd hx with hh|hh
    · exact .inl hh
    exact .inr (List.mem_append.mpr (.inl hh))
  exact .inr (List.mem_append.mpr (.inr hx))

omit t in
theorem extra_contact (hd : Register (I:=I) v R Q)
    (he : contactAt Q X (enroll v B₁ m)=true) :
    straddles X B₁.edge=true ∨ contactAt R X m=true := by
  obtain ⟨i,hi,hx⟩ := List.any_eq_true.mp he
  rcases extra_edges hd hi with rfl|hh
  · exact .inl hx
  exact .inr (List.any_eq_true.mpr ⟨_,hh,hx⟩)

end Sampled
end ConstrainedForest.Instance.TrailSystem
