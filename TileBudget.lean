import Palette
/-! Accounting by tile and group. For the owner of a green walk the
entire walk is present, for guests only the pieces inside the core are. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem.Palette
open Paint Kruskal
variable {I : Instance} {β : Type} [DecidableEq β] (A : Palette I β)
    (H : I.TrailSystem) (d : Table I.n) (p : Trail I) (q : Tile I) (j : Key I)

def outside (a : Fragment I) := ind (decide (a.side = none))*line A.outer a.seg
def inside (a : Fragment I) :=
  ind (H.green d j p || decide (a.side = some j))*line (A.inner j) a.seg
def onPieces (a : Fragment I) :=
  A.outside a + rs (H.groups d) (fun r => A.inside H d p r a)
def onSocket :=
  changes (H.hooksAt d true j p q) A.outer +
  changes (H.hooksAt d false j p q) (A.inner j) +
  ind (A.force j)*ind (H.hooked d j p q)
def socketBill := rs (H.groups d) (A.onSocket H d p q)
def charge := rs (H.pieces d p q) (A.onPieces H d p) + A.socketBill H d p q
def total := rs (H.tiles d p) (A.charge H d p)

theorem outside_nn (a : Fragment I) : 0 ≤ A.outside a :=
  Rat.mul_nonneg (ind_nonneg _) (ink_nn _ _)
theorem inside_nn (a : Fragment I) : 0 ≤ A.inside H d p j a :=
  Rat.mul_nonneg (ind_nonneg _) (ink_nn _ _)
theorem pieces_nn (a : Fragment I) : 0 ≤ A.onPieces H d p a :=
  Rat.add_nonneg (A.outside_nn a) (rs_nonneg (fun _ _ => A.inside_nn _ _ _ _ _))
theorem onSocket_nn : 0 ≤ A.onSocket H d p q j :=
  Rat.add_nonneg (Rat.add_nonneg (changes_nn _ _) (changes_nn _ _))
    (Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _))
theorem socket_nn : 0 ≤ A.socketBill H d p q :=
  rs_nonneg (fun _ _ => A.onSocket_nn _ _ _ _ _)
theorem charge_nn : 0 ≤ A.charge H d p q :=
  Rat.add_nonneg (rs_nonneg (fun _ _ => A.pieces_nn _ _ _ _)) (A.socket_nn _ _ _ _)
theorem total_nn : 0 ≤ A.total H d p :=
  rs_nonneg (fun _ _ => A.charge_nn _ _ _ _)

variable {H d p j}
theorem piece_core (hj : j ∈ H.groups d) (a : Fragment I)
    (ha : H.green d j p = true ∨ a.side = some j) :
    line (A.inner j) a.seg ≤ A.onPieces H d p a := by
  have hh := rs_ge (f:=fun r => A.inside H d p r a)
    (fun _ _ => A.inside_nn _ _ _ _ _) hj
  have he : A.inside H d p j a = line (A.inner j) a.seg := by
    rcases ha with h|h <;> simp [inside,h]
  dsimp only at hh
  rw [he] at hh
  exact Rat.le_trans hh ((show ∀ x y : Rat, 0 ≤ x → y ≤ x+y by intros; grind) _ _ (A.outside_nn _))

theorem piece_region {a : Fragment I} (ha : ∀ j, a.side = some j → j ∈ H.groups d) :
    line (A.region a.side) a.seg ≤ A.onPieces H d p a := by
  cases he : a.side with
  | some j => exact A.piece_core (ha j he) a (.inr he)
  | none =>
    have hh : 0 ≤ rs (H.groups d) (fun r => A.inside H d p r a) :=
      rs_nonneg (fun _ _ => A.inside_nn _ _ _ _ _)
    rw [onPieces,region,outside,he,decide_eq_true rfl,ind_true,Rat.one_mul]
    exact (show ∀ x y : Rat, 0 ≤ y → x ≤ x+y by intros; grind) _ _ hh

theorem green_charge (hj : j ∈ H.groups d) (hg : H.green d j p = true) :
    ink (A.inner j (q.source p)) (A.inner j (q.target p)) ≤ A.charge H d p q := by
  have hh := along (H.piece_walk d p q) (A.inner j)
  rw [changes,rs_map] at hh
  rw [charge,← Rat.add_zero (ink _ _)]
  exact price_add (Rat.le_trans hh (rs_mono (fun a _ => A.piece_core hj a (.inl hg))))
    (A.socket_nn _ _ _ _)
end ConstrainedForest.Instance.TrailSystem.Palette
