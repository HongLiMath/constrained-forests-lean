import Together
/-! Orient all the cuts of one class toward the same end and transfer a parity load to the local interval. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

def nearEnd (v : Branch I.n) (x : I.Vertex) (u : Branch I.n) :=
  toward v.top (H.splitLabel d M L a S u) x
def intervalAt (v : Branch I.n) (x : I.Vertex) (u w : Branch I.n) :=
  diff (H.nearEnd d M L a S v x w) (H.nearEnd d M L a S v x u)

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

open FG Sampled Planar
variable {R : Book I.n} {u w₀ : Branch I.n}
namespace Gathered
variable (g : H.Gathered d M L a S v x z R) (t : H.Sampled d M L a W S)
    (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M))
include g t

omit t in
theorem regional : v ∈ H.sourceBook L a := (proper_region.mp g.source).1
omit t in
theorem subset (hs : InSet R Q) : H.Gathered d M L a S v x z Q :=
  ⟨g.source,g.sparse,g.fst,g.snd,fun _ he => g.ord _ (hs _ he),
    fun _ he => g.path _ (hs _ he),fun _ he => g.low _ (hs _ he),
    fun _ he _ hf => g.pair _ (hs _ he) _ (hs _ hf)⟩
theorem below (hq : q ∈ R) : sub q.top v.top := by
  obtain ⟨A,ha,hm⟩ := g.low _ hq
  exact sub_trans (low_iff.mp hm).2.1 ((t.joined.member _ g.regional).2.1.below _ ha)

theorem ordered (hq : q ∈ R) (hr : r ∈ R) :
    sub (H.nearEnd d M L a S v x q) (H.nearEnd d M L a S v x r) ∨
      sub (H.nearEnd d M L a S v x r) (H.nearEnd d M L a S v x q) :=
  t.along_path (t.joined.is_block g.regional) (g.ord _ hq) (g.below t hq) (g.ord _ hr)
    (g.below t hr) g.fst g.snd (g.path _ hq) (g.path _ hr)

omit g t in
theorem near_sub (q : Branch I.n) : sub (H.nearEnd d M L a S v x q) v.top :=
  wing_sub _ _ _

include h
theorem interval_load (hq : q ∈ R) (hr : r ∈ R)
    (hs : sub (H.nearEnd d M L a S v x q) (H.nearEnd d M L a S v x r)) :
    loadOn (H.regionVector d M L a false v) (H.intervalAt d M L a S v x q r) ≤ 1/64 := by
  apply Rat.le_trans _ (g.pair q hq r hr)
  apply (show ∀ a b : Rat, a=b → a ≤ b by intro a b h;rw [h];exact Rat.le_refl)
  rw [intervalAt,←Sampled.mix_nested hs,leg_load,leg_load]
  apply rs_congr
  intro e he
  obtain ⟨hx,hy,_⟩ := t.vector_legal h g.regional false e he
  rw [straddles_mix,straddles_mix]
  have hv (u : Branch I.n) : straddles (H.nearEnd d M L a S v x u) (legEnd e)=
      straddles (H.splitLabel d M L a S u) (legEnd e) :=
    wing_hit (i:=legEnd e) (A:=v.top) hx hy _ _
  rw [hv,hv]

end Gathered
end ConstrainedForest.Instance.TrailSystem
