import Canopy
/-! Delete all unretained records and attach the nearest retained descendants instead. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

def squashRow (keep : Mask n → Bool) (D : Book n) (q : Branch n) :=
  if keep q.top then [widen keep D q] else []

def squash (keep : Mask n → Bool) (D : Book n) := D.flatMap (squashRow keep D)
def Survives (keep : Mask n → Bool) (D : Book n) (r : Branch n) :=
  ∃ q ∈ D, keep q.top = true ∧ r=widen keep D q

variable {D : Book n} {keep : Mask n → Bool}
theorem in_squash : r ∈ squash keep D ↔ Survives keep D r := by
  simp only [squash,List.mem_flatMap,squashRow,Survives]
  constructor
  · rintro ⟨q,hq,hr⟩
    split at hr
    next he => exact ⟨q,hq,he,List.mem_singleton.mp hr⟩
    next => simp at hr
  · rintro ⟨q,hq,hk,rfl⟩
    exact ⟨q,hq,by simp [hk]⟩

namespace History
variable (d : History u P D)
include d
theorem contracted_forest (h : History u B L) (hi : InSet D L) (keep : Mask n → Bool) :
    Canopy (ZeroOn u) (Survives keep D) (frontier keep D B) (L.flatMap (squashRow keep D)) := by
  induction h with
  | @leaf X hx hz =>
    have he := (History.guide d (fun _ hv => hv)).absent _ hz
    rw [frontier,read_empty _ _ he]
    exact Canopy.one (Layout.leaf hx hz)
  | @node q f _ _ _ ih =>
    have hq := hi _ (List.mem_cons_self ..)
    have ht : Canopy (ZeroOn u) (Survives keep D) (widen keep D q).kids
        (q.kids.flatMap (fun A => (f A).flatMap (squashRow keep D))) :=
      Canopy.join (f:=frontier keep D) (fun A ha => ih A ha (fun _ he => hi _
        (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨A,ha,he⟩))))
    rw [d.front_eq hq,List.flatMap_cons,List.flatMap_assoc,squashRow]
    cases he : keep q.top with
    | false => exact ht
    | true => exact Canopy.one (ht.finish (d.wide hq keep) ⟨q,hq,he,rfl⟩)

theorem contracted (hp : keep P = true) :
    Layout (ZeroOn u) (Survives keep D) P (squash keep D) := by
  have hf := d.contracted_forest d (fun _ hx => hx) keep
  have hh : frontier keep D P = [P] := by
    cases d with
    | leaf _ _ => exact read_empty _ _ (by simp)
    | @node q f hl hr hs =>
      rw [History.front_eq (Layout.node hl hr hs) (List.mem_cons_self ..),if_pos hp]
  rw [hh] at hf
  exact hf.only
end History
end ConstrainedForest.Strata
