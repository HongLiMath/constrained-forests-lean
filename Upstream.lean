import PostTips
/-! An outside source never has both endpoints in one block. Its contributions on disjoint subpieces therefore add. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def Upstream (A : I.Cut) := ∀ x y, q.owns x y=true → up A x=true → up A y=true → False

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

theorem upstream_child (ha : A ∈ q.kids) : Upstream q A :=
  fun _ _ hh hx hy => q.separated hh ha hx hy

namespace Upstream
variable (g : Upstream q A)
include g
theorem narrower (hs : sub B A) : Upstream q B :=
  fun u v hh hx hy => g _ _ hh (up_sub hs u hx) (up_sub hs v hy)

theorem lands_owned (hs : sub U A) (he : q.owns p l=true) :
    lands A U p l=(up U p != up U l) := by
  have hx := up_sub hs p
  have hy := up_sub hs l
  have hf := g _ _ he
  apply Bool.eq_iff_iff.mpr
  rw [lands_iff,bne_iff_ne]
  grind

theorem split (hu : sub U A) (hv : sub V A) (hd : disj U V) :
    H.sourceCut d M q (cup U V)=H.sourceCut d M q U+H.sourceCut d M q V := by
  rw [sourceCut,sourceCut,sourceCut,←eval_add]
  congr 1
  funext x y
  dsimp only
  rw [up_cup,up_cup]
  cases he : q.owns x y with
  | false => simp
  | true =>
    have hy := g x y he
    have h1 := up_sub hu x
    have h2 := up_sub hu y
    have h3 := up_sub hv x
    have h4 := up_sub hv y
    have h5 := up_disj hd x
    have h6 := up_disj hd y
    cases ex : up U x <;> cases ey : up U y <;> cases fx : up V x <;> cases fy : up V y <;>
      first | decide +kernel | grind
end Upstream

namespace Sampled
variable (t : H.Sampled d M L a W S)
include t
theorem upstream_of_external (ha : IsBlock H.P (H.sourceBook L a) A)
    (hr : r ∈ H.sourceBook L a) (hn : ¬ sub r.top A) : Upstream r A := by
  rintro (_|x) (_|y) he hx hy <;> try contradiction
  exact hn (t.joined.block_owner ha hr he hx hy)

theorem upstream_of_pos (ha : IsBlock H.P (H.sourceBook L a) A)
    (hr : r ∈ H.sourceBook L a) (hp : 0 < H.sourceCut d M r A) :
    ¬ sub r.top A ∧ Upstream r A := by
  suffices hn : ¬ sub r.top A from ⟨hn,t.upstream_of_external ha hr hn⟩
  intro hs
  unfold sourceCut evaluate at hp
  obtain ⟨e,_,he⟩ := rs_pos hp
  dsimp only at he
  have hx : (r.owns e.x e.y && (up A e.x != up A e.y))=true := by
    cases hz : (r.owns e.x e.y && (up A e.x != up A e.y)) with
    | true => rfl
    | false =>
      rw [hz,show ind false=0 by rfl,Rat.mul_zero] at he
      exact False.elim (Rat.lt_irrefl he)
  obtain ⟨hx,hy⟩ := Bool.and_eq_true _ _ |>.mp hx
  obtain ⟨hu,hv⟩ := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hx).1
  rw [up_sub hs _ hu,up_sub hs _ hv] at hy
  contradiction
end Sampled
end ConstrainedForest.Instance.TrailSystem
