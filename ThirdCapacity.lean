import ListGW
/-! Give free edges one unit of fractional capacity and restoration edges one third. -/
set_option autoImplicit false
namespace ConstrainedForest.Restore
open BSet FG
variable {α : Type} {n : Nat} {d : BSet (Fin n) → Bool} (h : Proper d)

abbrev Arcs (n : Nat) := List (Bool × Edge (Fin n))

def pool (D G : Graph (Fin n)) : Arcs n :=
  (D.map (Prod.mk true))++(G.map (Prod.mk false))
def bill (p : Edge (Fin n) → Rat) (a : Bool × Edge (Fin n)) :=
  if a.1 then p a.2 else 0
def level (a : Bool × Edge (Fin n)) : Rat := if a.1 then 1/3 else 1
def recover (D G : Graph (Fin n)) (p : Edge (Fin n) → Rat) :=
  (((buy (pool D G) Prod.snd (bill p) h).filter Prod.fst).map Prod.snd)


variable {D G L T S : Graph (Fin n)} {p : Edge (Fin n) → Rat} {A : BSet (Fin n)}

theorem tag_mem {a : Bool × Edge (Fin n)} :
    a ∈ pool D G ↔ (a.1=true ∧ a.2 ∈ D) ∨ (a.1=false ∧ a.2 ∈ G) := by
  cases a
  simp [pool]
  grind

theorem bills (hp : ∀ i ∈ D, 0 ≤ p i) (G : Graph (Fin n)) :
    ∀ a ∈ pool D G, 0 ≤ bill p a := by
  intro a ha
  rcases tag_mem.mp ha with ⟨he,hm⟩|⟨he,_⟩
  · simpa [bill,he] using hp _ hm
  · simp [bill,he,Rat.le_refl]

theorem budget (p : Edge (Fin n) → Rat) (D G : Graph (Fin n)) :
    rs (pool D G) (fun a => level a*bill p a) = (1/3)*rs D p := by
  simp only [pool,rs_append,rs_map,level,bill,if_true,Bool.false_eq_true,if_false,
    Rat.mul_zero,rs_zero,Rat.add_zero,rs_smul]

theorem third (hf : Stable G A → 3 ≤ width D A) :
    1 ≤ Circular.mass (pool D G) Prod.snd level A := by
  have he : Circular.mass (pool D G) Prod.snd level A =
      1/3*(width D A:Rat)+(width G A:Rat) := by
    rw [Circular.mass,pool,rs_append,rs_map,rs_map,width_cast,width_cast]
    simp [level,rs_smul]
  rw [he]
  have hn : (0:Rat) ≤ 1/3 := by decide +kernel
  by_cases hz : Stable G A
  · have hw : 3 ≤ (width D A:Rat) := by exact Rat.natCast_le_natCast.mpr (hf hz)
    rw [stable_iff.mp hz,Rat.natCast_ofNat,Rat.add_zero]
    exact Rat.le_trans (show (1:Rat) ≤ 1/3*3 by decide +kernel)
      (Rat.mul_le_mul_of_nonneg_left hw hn)
  · have hu : 1 ≤ width G A := by rw [stable_iff] at hz;omega
    have hw : 1 ≤ (width G A:Rat) := Rat.natCast_le_natCast.mpr hu
    have hv : 0 ≤ (width D A:Rat) := Rat.natCast_nonneg
    have := Rat.mul_nonneg hn hv
    grind

theorem paid_sum (p : Edge (Fin n) → Rat) (Z : Arcs n) :
    rs ((Z.filter Prod.fst).map Prod.snd) p=rs Z (bill p) := by
  rw [rs_map,rs_filter]
  apply rs_congr
  intro a _
  cases he : a.1 <;> simp [bill,he]
end ConstrainedForest.Restore
