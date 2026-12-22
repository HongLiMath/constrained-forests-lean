import RaiseCuts
/-! Orient every split toward a common endpoint. The resulting sets are linearly ordered by inclusion. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

def toward (A X : I.Cut) (x : I.Vertex) := wing A X (X x)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t

omit t in
theorem toward_first (hx : A x=true) (X : I.Cut) : toward A X x x=true :=
  wing_iff.mpr ⟨hx,rfl⟩
omit t in
theorem toward_last (hs : straddles X (x,z)=true) (A : I.Cut) : toward A X x z=false :=
  Bool.eq_false_iff.mpr fun h => (straddles_eq.mp hs) (wing_iff.mp h).2.symm

theorem along_path (ha : IsBlock H.P (H.sourceBook L a) A)
    (hq : q ∈ H.ordList L a) (hs : sub q.top A) (hr : r ∈ H.ordList L a) (ht : sub r.top A)
    (hx : A x=true) (hz : A z=true)
    (he : straddles (H.splitLabel d M L a S q) (x,z)=true)
    (hf : straddles (H.splitLabel d M L a S r) (x,z)=true) :
    let U := toward A (H.splitLabel d M L a S q) x
    let V := toward A (H.splitLabel d M L a S r) x
    sub U V ∨ sub V U := by
  rcases t.compatible ha hq hs hr ht (H.splitLabel d M L a S q x)
      (H.splitLabel d M L a S r x) with hh|hh|hd|hc
  · exact .inl hh
  · exact .inr hh
  · exact False.elim (Bool.noConfusion ((hd x (toward_first hx _)).symm.trans (toward_first hx _)))
  · have h1 := toward_last he A
    have h2 := toward_last hf A
    unfold toward at h1 h2
    rw [←hc] at hz
    simp [cup,h1,h2] at hz

omit t in
theorem mix_nested (hs : sub U V) : mixCut U V=diff V U := by
  funext i
  have := hs i
  unfold mixCut diff
  cases hu : U i <;> cases hv : V i <;> first | rfl | grind

omit t in
theorem order_mass (he : sub U V ∨ sub V U) (hm : ConstrainedForest.mass U ≤ ConstrainedForest.mass V) :
    sub U V := he.elim id (fun hv => card_reverse hv (by
      rw [mass_card,mass_card] at hm
      exact_mod_cast hm))

end Sampled
end ConstrainedForest.Instance.TrailSystem
