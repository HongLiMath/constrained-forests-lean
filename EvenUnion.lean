import CutWidth
/-! Submodularity gives an even incidence count on a union of minimum shores avoiding one vertex. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

structure Thick : Prop where
  support : Supported V G
  lower : ∀ X, width G X < 2 → Constant V X

def many (U : List (BSet α)) : BSet α := fun i => U.any fun A => A i

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

theorem Constant.width_zero (h : Constant V X) (hs : Supported V G) : width G X=0 :=
  stable_iff.mp fun _ he => h _ (hs _ he).1 _ (hs _ he).2

theorem inc_compl (G : Graph α) (X : BSet α) :
    incidence G X + incidence G (compl X) = 2*G.length := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    simp only [incidence,List.length_cons,compl]
    cases X e.1 <;> cases X e.2 <;> simp [Bool.toNat] <;> omega

theorem inc_zero (G : Graph α) : incidence G nil = 0 := by
  induction G with
  | nil => rfl
  | cons e G ih => rw [incidence,ih]; rfl

namespace Thick
variable (h : Thick V G)
include h
theorem connected : Connected V G :=
  fun _ hx => h.lower _ (by rw [stable_iff.mp hx];decide)

theorem even (hx : width G X ≤ 2) : incidence G X % 2 = 0 := by
  rw [parity]
  by_cases he : width G X < 2
  · rw [(h.lower X he).width_zero h.support]
  · omega

theorem intersection (hx : width G X ≤ 2) (hy : width G Y ≤ 2) (hz : z ∈ V)
    (h1 : X z=false) (h2 : Y z=false) : width G (cap X Y) ≤ 2 := by
  have hm := width_submodular G X Y
  by_cases hl : width G (cup X Y) < 2
  · have hd (u : α) (hu : u ∈ V) : cap X Y u=false := by
      have hc := h.lower _ hl u hu z hz
      simp [cup,h1,h2] at hc
      simp [cap,hc]
    have hc : Constant V (cap X Y) := fun _ ha _ hb => (hd _ ha).trans (hd _ hb).symm
    rw [hc.width_zero h.support];decide
  · omega

theorem union_even (hz : z ∈ V) (U : List (BSet α))
    (hu : ∀ A ∈ U, width G A ≤ 2 ∧ A z=false) :
    incidence G (many U) % 2 = 0 := by
  cases U with
  | nil => rw [show many ([]:List (BSet α)) = nil from rfl,inc_zero]
  | cons A U =>
    have ha := hu A List.mem_cons_self
    have ht := union_even hz U (fun B hb => hu B (List.mem_cons_of_mem _ hb))
    have hi : incidence G (cap A (many U)) % 2=0 := by
      have he : cap A (many U)=many (U.map (cap A)) := by
        apply BSet.ext
        intro i
        simp [many,cap]
        grind
      rw [he]
      apply union_even hz
      intro B hb
      obtain ⟨C,hc,rfl⟩ := List.mem_map.mp hb
      have hd := hu C (List.mem_cons_of_mem _ hc)
      exact ⟨h.intersection ha.1 hd.1 hz ha.2 hd.2,by simp [cap,ha.2]⟩
    have := h.even ha.1
    have := inc_modular G A (many U)
    change incidence G (cup A (many U)) % 2 = 0
    omega
termination_by U.length
decreasing_by all_goals simp_all
end Thick
end ConstrainedForest.FG
