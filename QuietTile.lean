import SocketBudget
/-! Away from the two crossings of its own core, every change of color
is witnessed by a paid piece, a hook, or a forced interface. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem.Palette
open Paint Kruskal
variable {I : Instance} {β : Type} [DecidableEq β]
    {A : Palette I β} {H : I.TrailSystem} {d : Table I.n}
    {p : Trail I} {q : Tile I} {j : Key I} {y : I.Point} {w : β → β → Rat}
    (h : A.Fits H d w) (hc : H.Placed d y) (hp : p ∈ H.G) (hq : q ∈ H.tiles d p)

theorem at_region (A : Palette I β) (H : I.TrailSystem) (d : Table I.n) (p : Trail I)
    (v : Pin I) (s : LineSeg I) :
    line (A.region (H.sector d v)) s ≤ A.onPieces H d p ⟨H.sector d v,s⟩ :=
  A.piece_region (fun _ h => (retained_iff.mp (sector_found h).1).1)

include h hc hp hq
theorem Fits.quiet (hu : ∀ r, H.splitter d p q = some r → H.green d r p = false) :
    ink (A.physical H d (q.source p)) (A.physical H d (q.target p)) ≤ A.charge H d p q := by
  rw [charge,pieces]
  cases he : H.splitter d p q with
  | none =>
    simp only [rs_cons,rs_nil,Rat.add_zero]
    have hs := A.at_region H d p (q.source p) (q.whole p)
    rw [physical,physical,← hc.no_split_sector hp hq he,← Rat.add_zero (ink _ _)]
    exact price_add hs (A.socket_nn _ _ _ _)
  | some j =>
    simp only [rs_cons,rs_nil,Rat.add_zero]
    let s := H.socket d j p q
    let t := H.interfaceAt d j p q
    have hs := h.foreign hc hp hq he (hu j he)
    have hh : ink (A.region (H.sector d (q.source p)) s)
        (A.region (H.sector d (q.target p)) s) ≤ A.socketBill H d p q := by
      rcases hc.split_sectors hp hq he with ⟨hx,hy⟩|⟨hx,hy⟩
      · rw [hx,hy,ink_comm]; exact hs
      · rw [hx,hy]; exact hs
    exact ink_chain (A.at_region H d p (q.source p) (q.headSeg p t))
      (A.at_region H d p (q.target p) (q.tailSeg p t)) hh

omit h hq in
theorem without_crossing (hj : j ∈ H.groups d) (hg : H.green d j p = true)
    (hu : H.breaksTile d j p q = false) :
    ∀ r, H.splitter d p q = some r → H.green d r p = false := by
  intro r he
  obtain ⟨hr,ht⟩ := splitter_found he
  cases hb : H.green d r p with
  | false => rfl
  | true =>
    have h1 := hc.own_unique hp hj (retained_iff.mp hr).1
      (green_iff.mp hg).2.1 (green_iff.mp hb).2.1
    rw [← h1,hu] at ht
    contradiction
end ConstrainedForest.Instance.TrailSystem.Palette
