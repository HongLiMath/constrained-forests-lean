import Parity
import EndWindow
/-! Exact crossing-count averages over finitely many regular levels. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal
def bestSample (ds : Mesh) (f : Rat → Rat) :=
  ((argmin (fun v : Slice => f v.x) ds).getD ⟨0,0⟩).x

theorem Part.min_sample {a b : Rat} {xs : List Rat} {ds : Mesh}
    (h : Part a b xs ds) (hab : a < b) (f : Rat → Rat) :
    (∃ v ∈ ds, v.x = bestSample ds f) ∧
      (b-a)*f (bestSample ds f) ≤ area ds f := by
  have hn : ds ≠ [] := by
    intro he
    have hh := h.length
    rw [he] at hh
    change 0 = b-a at hh
    grind
  obtain ⟨v,hv⟩ := argmin_exists (w:=fun v : Slice => f v.x) (List.exists_mem_of_ne_nil _ hn)
  obtain ⟨hi,hl⟩ := argmin_spec hv
  have ht := h.mono (f:=fun _ => f v.x) (g:=f) hl
  rw [area_const,h.length] at ht
  rw [bestSample,hv]
  exact ⟨⟨v,hi,rfl⟩,ht⟩

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def breakValues (j : Key I) (p : Trail I) := (H.tiles d p).flatMap (fun q =>
  let f := H.edgePhi d j p q.edge
  [f q.cell.x,f q.cell.y])
def critical (j : Key I) := values (H.vertexPhi d j) ++ H.G.flatMap (H.breakValues d j)
def bandMesh (j : Key I) :=
  mesh (H.sigma d j) (topBand (H.sigma d j)) (H.critical d j)
structure Regular (j : Key I) (z : Rat) : Prop where
  lo : H.sigma d j < z
  hi : z < topBand (H.sigma d j)
  avoids : z ∉ H.critical d j

variable {H d} {p : Trail I} {q : Tile I} {j : Key I} {s : Rat}
theorem breaks_in (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (j : Key I) :
    H.edgePhi d j p q.edge q.cell.x ∈ H.critical d j ∧
    H.edgePhi d j p q.edge q.cell.y ∈ H.critical d j := by
  constructor
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,hp,
      List.mem_flatMap.mpr ⟨q,hq,List.mem_cons_self⟩⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,hp,
      List.mem_flatMap.mpr ⟨q,hq,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩)

theorem Regular.vertex (hz : H.Regular d j s) (x : I.Vertex) : s ≠ H.vertexPhi d j x := by
  intro he
  exact hz.avoids (he.symm ▸ (show H.vertexPhi d j x ∈ H.critical d j from
    List.mem_append_left _ (mem_values _ _)))

theorem Regular.ends (hz : H.Regular d j s) (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) :
    s ≠ H.edgePhi d j p q.edge q.cell.x ∧ s ≠ H.edgePhi d j p q.edge q.cell.y := by
  have hh := breaks_in hp hq j
  exact ⟨fun he => hz.avoids (he.symm ▸ hh.1),fun he => hz.avoids (he.symm ▸ hh.2)⟩

namespace Priced
variable (h : H.Priced d)
include h
theorem mesh_part (hj : j ∈ H.groups d) :
    Part (H.sigma d j) (topBand (H.sigma d j)) (H.critical d j) (H.bandMesh d j) :=
  mesh_spec (Rat.le_of_lt (band_range (h.sigma_pos hj)).1) _
theorem mesh_regular (hj : j ∈ H.groups d) {v : Slice} (hv : v ∈ H.bandMesh d j) :
    H.Regular d j v.x := by
  have hm := h.mesh_part hj
  exact ⟨(hm.valid _ hv).2.1,(hm.valid _ hv).2.2,hm.avoids _ hv⟩

theorem integral_count (hp : p ∈ H.G) (hj : j ∈ H.groups d) :
    area (H.bandMesh d j) (H.crossCount d j p) = H.varSum d j p := by
  unfold crossCount varSum
  rw [area_rs]
  apply rs_congr
  intro q hq
  have hb := breaks_in hp hq j
  exact (h.mesh_part hj).band_measure (Rat.le_of_lt (band_range (h.sigma_pos hj)).1) hb.1 hb.2

theorem minimize (hj : j ∈ H.groups d) (f : Rat → Rat) :
    let s := bestSample (H.bandMesh d j) f
    H.Regular d j s ∧ (topBand (H.sigma d j)-H.sigma d j)*f s ≤ area (H.bandMesh d j) f := by
  obtain ⟨⟨v,hv,he⟩,hm⟩ := (h.mesh_part hj).min_sample (band_range (h.sigma_pos hj)).1 f
  exact ⟨he ▸ h.mesh_regular hj hv,hm⟩
end Priced
end Instance.TrailSystem
end ConstrainedForest
