import CFRegionBalance
/-! On a foreign region the charge remains sufficient after removing the principal variation. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem.Palette
open Paint Kruskal BSet FG FourWay Strata Off
variable {I : Instance}  {β : Type} [DecidableEq β]
    {A : Palette I β} {H : I.TrailSystem} {d : Table I.n}
    {p : Trail I} {q : Tile I} {j k : Key I} {y : I.Point} {v : Pin I}
    {w : β → β → Rat} {L : Book I.n} {a : I.Cut → Bool} {M : Engine I}
    {U : I.Cut} {D : Gates I} {n : Nat} {r : Branch I.n} {Z : Fin 2 → I.Cut}

variable (h : A.Fits H d w) (hc : H.Placed d y) (hp : p ∈ H.G) (hq : q ∈ H.tiles d p)

def fixedCost (A : Palette I β) (H : I.TrailSystem) (d : Table I.n)
    (p : Trail I) (j : Key I) (q : Tile I) :=
  rs (H.pieces d p q) (fun a => line (A.inner j) a.seg)
def adjusted (A : Palette I β) (H : I.TrailSystem) (d : Table I.n)
    (p : Trail I) (j : Key I) (a : Fragment I) :=
  A.onPieces H d p a - line (A.inner j) a.seg

theorem fixed_sum :
    rs (H.tiles d p) (A.fixedCost H d p j)=changes (H.parts d p) (A.inner j) := by
  rw [parts,changes,rs_map,fragments,rs_flat]
  rfl

theorem fixed_ends :
    ink (A.inner j (q.source p)) (A.inner j (q.target p)) ≤ A.fixedCost H d p j q := by
  have hh := along (H.piece_walk d p q) (A.inner j)
  rw [changes,rs_map] at hh
  exact hh

theorem fixed_le (hj : j ∈ H.groups d) (hg : H.green d j p=true) :
    A.fixedCost H d p j q≤A.charge H d p q := by
  rw [charge,←Rat.add_zero (A.fixedCost _ _ _ _ _)]
  exact price_add (rs_mono (fun a _ => A.piece_core hj a (.inl hg))) (A.socket_nn _ _ _ _)

theorem after_fixed :
    A.charge H d p q-A.fixedCost H d p j q =
    rs (H.pieces d p q) (A.adjusted H d p j) + A.socketBill H d p q := by
  unfold adjusted charge fixedCost
  rw [rs_sub]
  grind

include hc in
theorem rebate_region (hj : j ∈ H.groups d) (hg : H.green d j p=true) {a : Fragment I}
    (ha : ∀ k, a.side=some k → k ∈ H.groups d) (hn : a.side≠some j) :
    line (A.region a.side) a.seg ≤ A.adjusted H d p j a := by
  let g := fun k => A.inside H d p k a
  have hu := rs_omit hc.groups_nodup hj g
  have hv : g j=line (A.inner j) a.seg := by simp [g,inside,hg]
  have he : A.adjusted H d p j a=A.outside a+rs (without (H.groups d) j) g := by
    unfold adjusted onPieces
    rw [←hu,hv]
    grind
  rw [he]
  cases hh : a.side with
  | none =>
    have hm : 0≤rs (without (H.groups d) j) g := rs_nonneg (fun _ _ => A.inside_nn _ _ _ _ _)
    rw [outside,hh,region,decide_eq_true rfl,ind_true,Rat.one_mul]
    exact (show ∀ x y : Rat, 0≤y → x≤x+y by intros;grind) _ _ hm
  | some k =>
    have hk := mem_without.mpr ⟨ha _ hh,show k≠j from fun h => hn (h ▸ hh)⟩
    have hm := rs_ge (f:=g) (fun _ _ => A.inside_nn _ _ _ _ _) hk
    have hx : g k=line (A.inner k) a.seg := by simp [g,inside,hh]
    rw [hx] at hm
    exact (show ∀ x y z : Rat, 0≤y → x≤z → x≤y+z by intros;grind) _ _ _
      (A.outside_nn _) hm

include hc in
theorem reduced_at (hj : j ∈ H.groups d) (hg : H.green d j p=true) (hn : H.sector d v≠some j)
    (s : LineSeg I) :
    line (A.region (H.sector d v)) s ≤ A.adjusted H d p j ⟨H.sector d v,s⟩ :=
  rebate_region hc hj hg (fun _ he => (retained_iff.mp (sector_found he).1).1) hn
end ConstrainedForest.Instance.TrailSystem.Palette
