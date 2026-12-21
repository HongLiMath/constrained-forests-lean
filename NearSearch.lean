import NearCuts
/-! Enumerate by fixing one more vertex at every stage. Each live
prefix is stored as a minimum-cut completion, then duplicates are removed. -/
set_option autoImplicit false
namespace ConstrainedForest.Near
open Planar Off BSet
variable {n : Nat} (P : Mask n) (G : Graph n) (C : CutSolver (Node n)) (a : Fin n)

def request (L : List (Fin n × Bool)) : List (Node n × Bool) :=
  (none,false)::(some a,true)::L.map (fun p => (some p.1,p.2))
def propose (L : List (Fin n × Bool)) : List (Mask n) :=
  let X := trim P (C G (request a L))
  if X a && decide (boundary G (up X) ≤ 11/5) then [X] else []
def stage : List (Fin n) → List (Mask n)
  | [] => propose P G C a []
  | i::is =>
    let ys := stage is
    uniq (ys.flatMap fun X =>
      let t := is.map fun j => (j,X j)
      propose P G C a ((i,false)::t) ++ propose P G C a ((i,true)::t))
def enumerate := uniq ((List.finRange n).flatMap fun j => stage P G C j (List.finRange n))
variable {P G C a} {L : List (Fin n × Bool)} {X Y : Mask n} {is : List (Fin n)}

theorem proposed (h : X ∈ propose P G C a L) : NearCut P G X := by
  unfold propose at h
  dsimp only at h
  split at h
  next he =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at he
    rw [List.mem_singleton.mp h]
    exact ⟨trim_sub _ _,⟨a,he.1⟩,he.2⟩
  next => contradiction

theorem staged (h : X ∈ stage P G C a is) : NearCut P G X := by
  cases is with
  | nil => exact proposed h
  | cons i is =>
    rw [stage,in_uniq,List.mem_flatMap] at h
    obtain ⟨_,_,he⟩ := h
    rcases List.mem_append.mp he with hh|hh <;> exact proposed hh
theorem no_repeats (is : List (Fin n)) : (stage P G C a is).Nodup := by
  cases is with
  | nil => simp only [stage,propose]; split <;> simp
  | cons i is => exact uniq_nodup _

theorem offer (hg : Suitable P G) (hc : MinSource C) (hy : NearCut P G Y)
    (ha : Y a = true) (ht : ∀ p ∈ L, Y p.1 = p.2) :
    ∃ X ∈ propose P G C a L, ∀ p ∈ L, X p.1 = p.2 := by
  have hh : pinned (request a L) (up Y) := by
    intro p h
    rcases List.mem_cons.mp h with rfl|h
    · rfl
    rcases List.mem_cons.mp h with rfl|h
    · exact ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact ht q hq
  let Z := C G (request a L)
  have hp : pinned (request a L) Z ∧ boundary G Z ≤ boundary G (up Y) :=
    ⟨(hc G _ hg.nn _ hh).1,(hc G _ hg.nn _ hh).2.1⟩
  have ho : Z none = false := hp.1 _ (List.mem_cons_self ..)
  have hu : Z (some a) = true := hp.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hv : trim P Z a = true := (trim_eq (hy.1 _ ha) Z).trans hu
  have hw := Rat.le_trans hp.2 hy.2.2
  rw [← hg.trim_cost ho] at hw
  refine ⟨trim P Z,?_,?_⟩
  · change trim P Z ∈ (if trim P Z a && decide (boundary G (up (trim P Z)) ≤ 11/5)
      then [trim P Z] else [])
    simp [hv,hw]
  · intro p h
    have hz : Z (some p.1) = p.2 := hp.1 _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,h,rfl⟩)))
    by_cases hi : P p.1 = true
    · exact (trim_eq hi Z).trans hz
    · have h1 : trim P Z p.1 ≠ true := fun hx => hi (trim_sub P Z _ hx)
      have h2 : Y p.1 ≠ true := fun hx => hi (hy.1 _ hx)
      rw [← ht _ h]; grind
end ConstrainedForest.Near
