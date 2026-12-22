import FreeDye
/-! Assign the price of each core to its unique source and sum over the relevant subtree. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

def sourcePaint (q : Branch I.n) := rs (H.atSource d L a q) (H.paintPrice d M X)
def blockPaint (A : I.Cut) := branchSum (H.sourceBook L a) A (H.sourcePaint d M L a X)

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s)
include g h

theorem by_source (f : Key I → Rat) :
    rs (H.sourceBook L a) (fun q => rs (H.atSource d L a q) f)=rs (H.groups d) f := by
  simp only [atSource,rs_filter]
  rw [rs_swap]
  apply rs_congr
  intro j hj
  obtain ⟨q,hq,he,_⟩ := g.group_source h.placed.toPriced hj
  rw [rs_single (show (H.sourceBook L a).Nodup from g.plan.regional_layout.unique) hq]
  · simp [he,Rat.one_mul]
  · intro r _ hn
    simp [he,Ne.symm hn,Rat.zero_mul]

theorem by_ink (X : Fin 2 → I.Cut) :
    rs (H.sourceBook L a) (H.sourcePaint d M L a X)=H.paintTotal d M X :=
  g.by_source h _

theorem paint_sub (hs : ∀ q ∈ H.sourceBook L a, ¬sub q.top A → H.sourcePaint d M L a X q ≤ 0) :
    H.paintTotal d M X ≤ H.blockPaint d M L a X A := by
  rw [←g.by_ink h,blockPaint,branchSum]
  apply rs_mono
  intro q hq
  split
  · exact Rat.le_refl
  · rename_i hn
    exact hs _ hq (mt covered_iff.mpr hn)

theorem start_at (hj : j ∈ H.atSource d L a q) (hk : k ∈ H.starts d) (he : H.identified d k j) :
    q.owns (some k.1) (some k.2)=true := by
  have hs := g.atSource_split h hj
  rcases h.placed.key_sides (atSource_iff.mp hj).1 (start_key hk) he false with hx|hx
  · exact hs false _ _ hx.1 hx.2
  · exact hs true _ _ hx.2 hx.1

theorem paint_uniform (hc : ∀ x y, q.owns (some x) (some y)=true →
    hue X x=c ∨ hue X y=c) :
    H.sourcePaint d M L a X q ≤ 0 := by
  rw [sourcePaint,←rs_zero (H.atSource d L a q)]
  exact rs_mono (fun _ hj => solid_free M fun _ hk he => hc _ _ (g.start_at h hj hk he))

end Prepared
end ConstrainedForest.Instance.TrailSystem
