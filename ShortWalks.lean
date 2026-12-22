import AnchorLabel
/-! Enumerate short walks of two links that meet the outside of the specified child. A zero second step allows a single link. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

open FG
variable {x y z : Fin n} {G : Graph (Fin n)} {i : Edge (Fin n)}
    {α : Type} {Q : List α} {X : α → Mask n}


structure Hop (n : Nat) where
  first : Fin n
  via : Fin n
  last : Fin n
deriving DecidableEq
namespace Hop
variable (w : Hop n)
def path : Graph (Fin n) := [(w.first,w.via),(w.via,w.last)]
def cuts (U : Mask n) := (U w.first != U w.via) || (U w.via != U w.last)
def stays (U : Mask n) := U w.first=U w.via ∧ U w.via=U w.last
theorem misses (U : Mask n) : w.cuts U=false ↔ w.stays U := by simp [cuts,stays]
theorem meets (U : Mask n) :
    w.cuts U=true ↔ ∃ i ∈ w.path, straddles U i=true := by simp [path,cuts,straddles]
end Hop

variable (d : Table n) (r : Branch n) (A : Mask n)
def options :=
  ((allOrdered r.top).flatMap (fun i => (verts r.top).map (Hop.mk i.1 i.2))).filter fun w =>
    !A w.last && decide (d w.first w.via ≤ 10*r.p) && decide (d w.via w.last ≤ 10*r.p)

variable {d r A} {w : Hop n}
theorem options_iff : w ∈ options d r A ↔
    r.top w.first=true ∧ r.top w.via=true ∧ r.top w.last=true ∧ A w.last=false ∧
    d w.first w.via ≤ 10*r.p ∧ d w.via w.last ≤ 10*r.p := by
  rw [options,List.mem_filter,List.mem_flatMap]
  simp only [ordered_mem,List.mem_map,mem_verts,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨x,y⟩,⟨hx,hy⟩,z,hz,rfl⟩,⟨hn,ha⟩,hb⟩
    exact ⟨hx,hy,hz,hn,ha,hb⟩
  · rintro ⟨hx,hy,hz,hn,ha,hb⟩
    exact ⟨⟨(w.first,w.via),⟨hx,hy⟩,w.last,hz,rfl⟩,⟨hn,ha⟩,hb⟩
end ConstrainedForest.Strata
