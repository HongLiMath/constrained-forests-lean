import JointWeight
/-! The steps of a trace are precisely the child-parent incidences above its owner. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}


structure Rise (n : Nat) where
  parent : Branch n
  child : Mask n
deriving DecidableEq

def rises (L : Book n) := L.flatMap (fun r => r.kids.map (Rise.mk r))
def ascent (L : Book n) (q : Branch n) := (rises L).filter fun i => coveredBy q.top i.child

variable {i j : Rise n}
theorem rises_iff : i ∈ rises L ↔ i.parent ∈ L ∧ i.child ∈ i.parent.kids := by
  cases i with
  | mk r B =>
    unfold rises
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨s,hs,h⟩
      obtain ⟨A,ha,h'⟩ := List.mem_map.mp h
      cases h'
      exact ⟨hs,ha⟩
    · exact fun ⟨hr,hb⟩ => ⟨r,hr,List.mem_map.mpr ⟨B,hb,rfl⟩⟩

theorem ascent_iff :
    i ∈ ascent L q ↔ i.parent ∈ L ∧ i.child ∈ i.parent.kids ∧ sub q.top i.child := by
  rw [ascent,List.mem_filter,rises_iff,covered_iff,and_assoc]

theorem rise_sum (L : Book n) (f : Rise n → Rat) :
    rs (rises L) f=rs L (fun r => rs r.kids (fun B => f ⟨r,B⟩)) := by
  simp only [rises,rs_flat,rs_map]

theorem ascent_sum (L : Book n) (q : Branch n) (f : Rise n → Rat) :
    rs (ascent L q) f=rs L (fun r =>
      rs r.kids (fun B => if coveredBy q.top B then f ⟨r,B⟩ else 0)) := by
  rw [ascent,rs_filter,rise_sum]
  apply rs_congr
  intro r _
  apply rs_congr
  intro B _
  dsimp only
  cases coveredBy q.top B <;> simp [Rat.one_mul,Rat.zero_mul]

theorem same_child (hl : r.Legal) (ha : A ∈ r.kids) (hb : B ∈ r.kids)
    (hq : q.Legal) (hs : sub q.top A) (ht : sub q.top B) : A=B := by
  obtain ⟨x,hx⟩ := hq.nonempty
  exact hl.separate _ ha _ hb x (hs x hx) (ht x hx)
end ConstrainedForest.Strata
