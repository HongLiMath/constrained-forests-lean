import ThreeResidual
import Ordinary
/-! Apply the verified growth and reverse pruning to any priced list, allowing parallel edges. -/
set_option autoImplicit false
namespace ConstrainedForest.Restore
open BSet FG
variable {α : Type} {n : Nat}
def roundGW (I : Instance) := I.ordinary (I.runGrowth all).1

theorem round_spec (I : Instance) {x : I.Point} (hf : I.Fractional x)
    (hx : ∀ e, 0 ≤ x e) :
    I.feasible (roundGW I) ∧ I.cost (roundGW I) ≤ 2*pairCost x I.price := by
  have ht : I.feasible all := by
    intro S hs
    have h := hf S hs
    rw [I.capY_sum] at h
    obtain ⟨e,_,he⟩ := rs_pos (lt_le (show (0:Rat)<1 by decide) h)
    refine ⟨e,rfl,?_⟩
    intro hh
    change S (I.left e)=S (I.right e) at hh
    simp [Instance.cutBit,hh] at he
  have hg := I.growth_exists ht
  have hl : I.growth (I.runGrowth all).1 ≤ pairCost x I.price :=
    hg.dual hx (fun _ _ => rfl) hf
  exact ⟨hg.ordinary_spec.1,(show ∀ a b c d : Rat, a ≤ 2*b-2*c → 0 ≤ c → b ≤ d →
    a ≤ 2*d by intros;grind) _ _ _ _ hg.ordinary_cost hg.time_nonneg hl⟩

variable (D : List α) (e : α → Edge (Fin n)) (p : α → Rat)
    {d : BSet (Fin n) → Bool} (h : Proper d)

def safe (p : α → Rat) (a : α) := if 0 ≤ p a then p a else 0
def net : Instance where
  n := n
  m := D.length
  left i := (e (D.get i)).1
  right i := (e (D.get i)).2
  price i := safe p (D.get i)
  nonneg i := by unfold safe;split;assumption;exact Rat.le_refl
  f := d
  full := h.full
  symmetry := h.symm
  unionZero _ _ := h.union

def buy :=
  ((List.finRange D.length).filter (roundGW (net D e p h))).map D.get

variable {D e p}
theorem buy_sub : InSet D (buy D e p h) := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact List.get_mem _ _

theorem buy_price (hp : ∀ a ∈ D, 0 ≤ p a) (e : α → Edge (Fin n)) :
    rs (buy D e p h) p = (net D e p h).cost (roundGW (net D e p h)) := by
  rw [buy,rs_map,rs_filter,Instance.cost_sum]
  apply rs_congr
  intro i _
  change ind _ * _ = ind _ * safe p (D.get i)
  rw [safe,if_pos (hp _ (List.get_mem _ _))]
end ConstrainedForest.Restore
