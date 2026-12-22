import RegionalWitness
/-! Apply the two covering rounds to a list of terminal links, keeping their actual metric costs. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open Planar BSet Kruskal Rect Strata
variable {n : Nat} (P : Mask n) (d : Table n) (T : Graph (Fin n)) (E : CircuitFinder)
    (x : Fin n) (t : Rat) (Z : Links n)

def legEnd (e : Leg (Fin n)) : Edge (Fin n) := (e.x,e.y)
def legsBought := Circular.twice (verts P) Z legEnd (fun e => d e.x e.y) Leg.len t T E x
def coverGraph := (legsBought P d T E x t Z).map legEnd

structure Covered (G : Graph (Fin n)) : Prop where
  support : Supported (verts P) G
  price : t*rs G (fun e => d e.1 e.2) ≤ 24*linkCost d Z
  bound : ∀ X, Stable G X → (width T X=1 → loadOn Z X < t) ∧
    (width T X=2 → loadOn Z X < 2*t)

variable {P d T E x t Z} {X : Mask n} {G : Graph (Fin n)}

theorem leg_load (Z : Links n) (X : Mask n) : loadOn Z X=Circular.mass Z legEnd Leg.len X := by
  exact rs_congr fun _ _ => Rat.mul_comm _ _

theorem covered_graph (ha : Asinowski) (he : Hierholzer E) (ht : 0 < t)
    (hd : Nonneg P d) (hz : legal P Z) (hx : P x=true) (h : FG.Tree (verts P) T) :
    Covered P d T t Z (coverGraph P d T E x t Z) := by
  have hs : ∀ i ∈ Z, (legEnd i).1 ∈ verts P ∧ (legEnd i).2 ∈ verts P :=
    fun i hi => ⟨mem_verts.mpr (hz i hi).1,mem_verts.mpr (hz i hi).2.1⟩
  obtain ⟨h1,h2,h3⟩ := Circular.two_rounds ha he ht
    (w:=Leg.len) (c:=fun i => d i.x i.y) (P:=Z) (fun i hi => (hz i hi).2.2)
    (fun i hi => hd _ _ (hz i hi).1 (hz i hi).2.1) hs (mem_verts.mpr hx) h
  constructor
  · intro e he'
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he'
    exact hs _ (h1 i hi)
  · rw [coverGraph,rs_map]
    exact h2
  · intro X hm
    rw [leg_load]
    exact h3 _ hm
#print axioms covered_graph
end ConstrainedForest.FG
