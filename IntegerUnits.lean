import Polygons
/-! One common unit for the split weights and a positive scale.
Only the existence proof uses the expanded graph. -/
set_option autoImplicit false
namespace ConstrainedForest
theorem nonnegative_fraction {x : Rat} (hx : 0 ≤ x) :
    ∃ d k : Nat, 0 < d ∧ x*(d:Rat)=(k:Rat) := by
  by_cases he : 0 < x
  · exact ⟨_,_,x.den_pos,(rat_num_id he).2⟩
  · exact ⟨1,0,by decide,by rw [Rat.le_antisymm (Rat.not_lt.mp he) hx,Rat.zero_mul]; rfl⟩

theorem common_unit {xs : List Rat} (hx : ∀ x ∈ xs, 0 ≤ x) :
    ∃ (m : Nat) (k : Rat → Nat), 0 < m ∧ ∀ x ∈ xs, x*(m:Rat)=(k x:Rat) := by
  induction xs with
  | nil => exact ⟨1,fun _ => 0,by decide,by simp⟩
  | cons x xs ih =>
    obtain ⟨d,j,hd,hj⟩ := nonnegative_fraction (hx x List.mem_cons_self)
    obtain ⟨m,k,hm,hk⟩ := ih (fun a h => hx _ (List.mem_cons_of_mem _ h))
    refine ⟨m*d,fun a => if a=x then j*m else k a*d,Nat.mul_pos hm hd,?_⟩
    intro a ha
    dsimp only
    rw [Rat.natCast_mul]
    split
    next he =>
      subst a
      rw [Rat.natCast_mul,Rat.mul_comm (m:Rat),← Rat.mul_assoc,hj]
    next he =>
      have hm := (List.mem_cons.mp ha).resolve_left he
      rw [Rat.natCast_mul,← Rat.mul_assoc,hk _ hm]

namespace Planar
variable {n : Nat} {π : Drawing} {P : Mask n} {xs : List (Mask n)} {w : Mask n → Rat}
theorem Tree.realize (ha : Arrangement π) (hg : OneSum π) (h : Tree P xs)
    (hw : ∀ X ∈ xs, 0 ≤ w X) {s : Rat} (hs : 0 < s) :
    ∃ m k : Nat, 0 < m ∧ 0 < k ∧ s*(m:Rat)=(k:Rat) ∧
      Coding π P (fun a b => splitDist xs w a b * (m:Rat)) := by
  have hx : ∀ x ∈ s::xs.map w, 0 ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Rat.le_of_lt hs
    obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hx
    exact hw _ hX
  obtain ⟨m,k,hm,hk⟩ := common_unit hx
  have he := hk _ List.mem_cons_self
  have hn : 0 < k s := Rat.natCast_pos.mp (he ▸ Rat.mul_pos hs (Rat.natCast_pos.mpr hm))
  obtain ⟨V,d,f,hd,hf⟩ := h.code ha hg (fun X => k (w X))
  refine ⟨m,k s,hm,hn,he,V,d,f,hd,?_⟩
  intro a b ha hb
  rw [hf _ _ ha hb]
  unfold splitDist
  dsimp only
  rw [← rs_mul]
  apply rs_congr
  intro X hX
  rw [← hk (w X) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨X,hX,rfl⟩))]
  grind
end Planar
end ConstrainedForest
