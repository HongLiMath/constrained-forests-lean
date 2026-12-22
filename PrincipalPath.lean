import RebatePiece
/-! Separate the cost of the principal coloring from other physical changes along a green path. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem.Palette
open Paint Kruskal BSet FG FourWay Strata Off
variable {I : Instance}  {β : Type} [DecidableEq β]
    {A : Palette I β} {H : I.TrailSystem} {d : Table I.n}
    {p : Trail I} {q : Tile I} {j k : Key I} {y : I.Point} {v : Pin I}
    {w : β → β → Rat} {L : Book I.n} {a : I.Cut → Bool} {M : Engine I}
    {U : I.Cut} {D : Gates I} {n : Nat} {r : Branch I.n} {Z : Fin 2 → I.Cut}

variable (h : A.Fits H d w) (hc : H.Placed d y) (hp : p ∈ H.G) (hq : q ∈ H.tiles d p)
include h hc hp hq
theorem Fits.outside_quiet (hj : j ∈ H.groups d) (hg : H.green d j p=true)
    (hu' : H.breaksTile d j p q=false) (hx' : H.sector d (q.source p)≠some j)
    (hz' : H.sector d (q.target p)≠some j) :
    ink (A.physical H d (q.source p)) (A.physical H d (q.target p)) ≤ A.charge H d p q - A.fixedCost H d p j q := by
  have hu := without_crossing hc hp hj hg hu'
  rw [after_fixed,pieces]
  cases he : H.splitter d p q with
  | none =>
    simp only [rs_cons,rs_nil,Rat.add_zero]
    have hs := reduced_at (A:=A) hc hj hg hx' (q.whole p)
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
    exact ink_chain (reduced_at (A:=A) hc hj hg hx' (q.headSeg p t))
      (reduced_at (A:=A) hc hj hg hz' (q.tailSeg p t)) hh


omit hq in
theorem Fits.principal_path (hj : j ∈ H.groups d) (hg : H.green d j p=true)
    (hk : label (I:=I) p=some k) :
    A.score H d p ink ≤ ink (A.terminal k.1) (A.inner j (.site k.1)) +
      changes (H.parts d p) (A.inner j) + ink (A.inner j (.site k.2)) (A.terminal k.2) +
      5*(A.total H d p-changes (H.parts d p) (A.inner j)) := by
  obtain ⟨hr,ho,hn⟩ := green_iff.mp hg
  have hj' := retained_iff.mpr ⟨hj,hr⟩
  have ha := hc.key_terms (start_key (mem_starts.mpr ⟨p,hp,(own_iff.mp ho).1,hk⟩))
  let C := A.physical H d
  let S := fun v => H.sector d v=some j
  have hb : ¬S (.site k.2) := by simp [S,hc.terminal_sector ha.2]
  have hx := (hc.tile_route hp hk).two (S:=S) (u:=H.breaksTile d j p)
    (f:=fun v => ink (C v) (A.inner j v))
    (p:=fun q => tileScore p ink C q-A.fixedCost H d p j q-
      5*(A.charge H d p q-A.fixedCost H d p j q)) hb (fun q hq =>
    region_balance (hc.breaks_iff hp hq hj')
      (fun hv => by unfold C physical; rw [hv,region])
      (fun hv => by unfold C physical; rw [hv,region])
      fixed_ends (fixed_le hj hg) (h.outside_quiet hc hp hq hj hg)) hn
  dsimp only [C] at hx
  rw [rs_sub,rs_sub,rs_smul,rs_sub,fixed_sum,h.terminal hc ha.1,h.terminal hc ha.2,
    ink_comm (A.terminal k.2)] at hx
  exact (show ∀ x a b c d : Rat, x-b-5*(d-b)≤a+c → x≤a+b+c+5*(d-b) by
    intros;grind) _ _ _ _ _ hx
end ConstrainedForest.Instance.TrailSystem.Palette
