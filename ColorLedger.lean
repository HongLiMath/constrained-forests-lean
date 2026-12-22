import TrailScore
/-! Sum over all copies before passing back to the capacity scale. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem.Palette
open Paint Kruskal
variable {I : Instance} {β : Type} [DecidableEq β] (A : Palette I β)
    (H : I.TrailSystem) (d : Table I.n) (p : Trail I) (j : Key I)

theorem exterior_pieces : rs (H.fragments d p) A.outside = changes (H.outside d p) A.outer := by
  rw [TrailSystem.outside,changes,rs_map,rs_filter]
  rfl
theorem core_pieces : rs (H.fragments d p) (A.inside H d p j) =
    changes (H.greenAt d j p) (A.inner j) + changes (H.guestsAt d j p) (A.inner j) := by
  unfold inside
  cases he : H.green d j p <;>
    simp [greenAt,guestsAt,he,changes,parts,rs_map,rs_filter]
theorem piece_sum :
    rs H.G (fun p => rs (H.tiles d p) (fun q => rs (H.pieces d p q) (A.onPieces H d p))) =
      changes (H.G.flatMap (H.outside d)) A.outer +
      rs (H.groups d) (fun j => changes (H.belonging d j) (A.inner j) +
        changes (H.guests d j) (A.inner j)) := by
  have he : ∀ p, rs (H.tiles d p) (fun q => rs (H.pieces d p q) (A.onPieces H d p)) =
      changes (H.outside d p) A.outer + rs (H.groups d) (fun j =>
        changes (H.greenAt d j p) (A.inner j) + changes (H.guestsAt d j p) (A.inner j)) := by
    intro p
    rw [← rs_flat,← fragments]
    unfold onPieces
    rw [rs_add,A.exterior_pieces,rs_swap]
    exact congrArg (_ + ·) (rs_congr (fun j _ => A.core_pieces H d p j))
  simp only [he]
  rw [rs_add,rs_swap H.G (H.groups d)]
  simp only [belonging,guests,changes,rs_flat,rs_add]

def forced (j : Key I) := ind (A.force j)*
  rs H.G (fun p => rs (H.tiles d p) (fun q => ind (H.hooked d j p q)))
theorem socket_sum :
    rs H.G (fun p => rs (H.tiles d p) (A.socketBill H d p)) =
      rs (H.groups d) (fun j => changes (H.hooks d true j) A.outer +
        changes (H.hooks d false j) (A.inner j) + A.forced H d j) := by
  unfold socketBill
  have hs : ∀ p, rs (H.tiles d p) (fun q => rs (H.groups d) (A.onSocket H d p q)) =
      rs (H.groups d) (fun j => rs (H.tiles d p) (fun q => A.onSocket H d p q j)) :=
    fun _ => rs_swap _ _ _
  simp only [hs]
  rw [rs_swap]
  apply rs_congr
  intro j _
  simp only [onSocket,rs_add,rs_smul,forced,changes,hooks,rs_flat]

theorem overall : rs H.G (A.total H d) =
    changes (H.exterior d) A.outer +
    rs (H.groups d) (fun j => changes (H.coreNetwork d j) (A.inner j) + A.forced H d j) := by
  unfold total charge
  have hs := A.piece_sum H d
  have ht := A.socket_sum H d
  simp only [rs_add]
  rw [hs,ht,exterior,changes_add,changes_scale]
  have hx : changes ((H.groups d).flatMap (H.hooks d true)) A.outer =
      rs (H.groups d) (fun j => changes (H.hooks d true j) A.outer) := rs_flat _ _ _
  rw [hx]
  simp only [coreNetwork,otherEdges,changes_add,rs_add]
  grind
end ConstrainedForest.Instance.TrailSystem.Palette
