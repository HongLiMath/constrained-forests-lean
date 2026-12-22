import CompatibleWings
/-! Small landing sets cannot be disjoint or cover the child. Hence a single prefix order suffices. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

theorem disjoint_ports (hv : v ∈ H.ordList L a) (ha : A ∈ v.kids)
    (hu : sub U A) (hw : sub V A) (hd : disj U V) :
    H.arrival d M A U + H.arrival d M A V + H.nodeMass d M v ≤
      H.bar d M A + H.sourceCut d M v U + H.sourceCut d M v V := by
  have hl := t.ord_legal hv
  have hk := t.ord_len hv
  have he := arrival_part (H:=H) (d:=d) (M:=M) hl hk ha (sub_refl A)
  rw [arrives_all,port_all hl hk ha] at he
  rw [arrival_part hl hk ha hu,arrival_part hl hk ha hw,he]
  exact (show ∀ c e m x y z : Rat, x+y ≤ z →
    c+x+(e+y)+m ≤ m+z+c+e by intros;grind) _ _ _ _ _ _ (h.other_two hd)

omit t h in
theorem port_arith : ∀ τ u m x y : Rat, 8*τ ≤ 1 → 1000000000*u ≤ 1 →
    1-u ≤ m → x ≤ τ → y ≤ τ → m ≤ x+y → False := by intros;grind

include hi
theorem small_nested (hv : v ∈ H.ordList L a) (ha : A ∈ v.kids)
    (hq : q ∈ H.ordList L a) (hs : sub q.top A) (hr : r ∈ H.ordList L a) (ht : sub r.top A)
    (he : H.plainTrace d M L a S q A ≤ τ) (hf : H.plainTrace d M L a S r A ≤ τ)
    (hu : H.sourceCut d M v (wing A (H.splitLabel d M L a S q) b) ≤ τ)
    (hw : H.sourceCut d M v (wing A (H.splitLabel d M L a S r) c) ≤ τ)
    (hz : 8*τ ≤ 1) :
    let U := wing A (H.splitLabel d M L a S q) b
    let V := wing A (H.splitLabel d M L a S r) c
    sub U V ∨ sub V U := by
  have hb : IsBlock H.P (H.sourceBook L a) A := .inr ⟨_,(ordinary_iff.mp hv).1,ha⟩
  have hm := (t.rep_mass h hv).1
  have hn := up_tiny (by decide : 0 < 90)
  rcases t.compatible hb hq hs hr ht b c with hh|hh|hd|hc
  · exact .inl hh
  · exact .inr hh
  · have ho := t.disjoint_ports h hv ha (wing_sub _ _ _) (wing_sub _ _ _) hd
    exact False.elim ((show ∀ τ u m x y l r a : Rat, 8*τ ≤ 1 → 1000000000*u ≤ 1 →
      1-u ≤ m → x ≤ τ → y ≤ τ → 1-τ-u ≤ l → 1-τ-u ≤ r → a ≤ 2+u →
      l+r+m ≤ a+x+y → False by intros;grind) _ _ _ _ _ _ _ _ hz hn hm hu hw
        (t.wings h hi hq hb hs b he).1 (t.wings h hi hr hb ht c hf).1
        (t.contains_bar h hi hq hb hs) ho)
  · have hp := h.source_cup v (wing A (H.splitLabel d M L a S q) b)
      (wing A (H.splitLabel d M L a S r) c)
    rw [hc,port_all (t.ord_legal hv) (t.ord_len hv) ha] at hp
    exact False.elim (port_arith
      _ _ _ _ _ hz hn hm hu hw hp)

#print axioms small_nested

end Sampled
end ConstrainedForest.Instance.TrailSystem
