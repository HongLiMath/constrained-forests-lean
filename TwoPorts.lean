import PortCost
/-! Distinct external fibers are disjoint. The entire parent can support at most two ports. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

variable [DecidableEq α] {f : α → α}
namespace Sparse
variable (s : Sparse V h w G t)
include s


theorem two_ports (j : Projection V G C f) : (ports V C f).length ≤ 2 := by
  let P := ports V C f
  have hp : Pieces V (P.map (fibers V f)) :=
    Pieces.image (j.inside.unique.sublist List.filter_sublist)
      (fun _ _ => Subfamily.filtered s.unique _)
      (fun _ hx => (in_ports.mp hx).2)
      (fun _ _ _ _ _ hx hy => (in_fibers.mp hx).2.2.symm.trans (in_fibers.mp hy).2.2)
  have hu := hp.flat
  rw [← List.flatMap_def] at hu
  have ht := s.external_le hu
  rw [rs_flat] at ht
  have hb : rs P (fun _ => 9) ≤ rs P (fun x => 10 * rs (fibers V f x) (out h w V)) :=
    rs_mono fun _ hx => s.port_cost j hx
  rw [rs_const,rs_smul] at hb
  have ha := s.top
  have hv := s.tiny
  change P.length ≤ 2
  apply Decidable.byContradiction
  intro hn
  have hh := Rat.natCast_le_natCast (a:=3) (b:=P.length) |>.mpr (by omega)
  rw [Rat.natCast_ofNat] at hh
  grind

end Sparse
end ConstrainedForest.Cuts
