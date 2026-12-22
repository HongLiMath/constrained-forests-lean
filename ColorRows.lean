import Arena
/-! A finite family of colors yields actual inspectable rows.
No row is used on the wrong side of its nonzero requirements. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet Paint
variable {I : Instance} {l : Nat}
def cellOf (C : I.Vertex → Color l) (i : Fin l) : I.Cut :=
  fun v => decide (C v = some i)
def allRequired (I : Instance) (X : Fin l → I.Cut) := (List.finRange l).all fun i => I.f (X i)
theorem require_iff {X : Fin l → I.Cut} : I.allRequired X = true ↔ ∀ i, I.f (X i) = true := by
  simp [allRequired,mem_all]
theorem cell_apart (C : I.Vertex → Color l) : apart (cellOf C) := by
  intro i j v hi hj
  exact Option.some.inj ((of_decide_eq_true hi).symm.trans (of_decide_eq_true hj))
def completeColor (C : I.Vertex → Color 2) (v : I.Vertex) : Color 3 :=
  some (match C v with | none => 2 | some i => i.castSucc)
def pack (I : Instance) (C : I.Vertex → Color l) (h : I.allRequired (cellOf C) = true) :
    I.Packing l := ⟨cellOf C,require_iff.mp h,cell_apart C⟩

def tripleRows (I : Instance) (C : I.Vertex → Color 2) : List I.TestRow :=
  if h : I.allRequired (cellOf (completeColor C)) then
    let P := I.pack (completeColor C) h
    [⟨P.triple,.triple P⟩]
  else []
def conflictRows (I : Instance) (C : I.Vertex → Color l) : List I.TestRow :=
  if h : 0 < l ∧ I.allRequired (cellOf C) = true then
    let P := I.pack C h.2
    [⟨P.incompat h.1,.incompat P h.1⟩]
  else []

theorem conflict_test {C : I.Vertex → Color l} {y : I.Point}
    (hh : I.Tested y (I.conflictRows C)) (hl : 0 < l)
    (hr : I.allRequired (cellOf C) = true) :
    4*(l:Rat) ≤ ((I.pack C hr).incompat hl).dot y := by
  rw [conflictRows,dif_pos ⟨hl,hr⟩] at hh
  have ht := hh _ List.mem_cons_self
  change 2*((2*l:Nat):Rat) ≤ _ at ht
  rw [Rat.natCast_mul,Rat.natCast_ofNat,← Rat.mul_assoc,show (2:Rat)*2=4 by decide +kernel] at ht
  exact ht

theorem two_cells (C : I.Vertex → Color 2) :
    cellOf (completeColor C) 0 = cellOf C 0 ∧ cellOf (completeColor C) 1 = cellOf C 1 ∧
    cellOf (completeColor C) 2 = compl (cup (cellOf C 0) (cellOf C 1)) := by
  have he : ∀ a : Color 2, let b : Color 3 := some (match a with | none => 2 | some i => i.castSucc);       (decide (b = some 0) = decide (a = some 0)) ∧
      (decide (b = some 1) = decide (a = some 1)) ∧
      (decide (b = some 2) = !(decide (a = some 0) || decide (a = some 1))) := by
    rintro (_|i)
    · decide +kernel
    · have ht : i=0 ∨ i=1 := by omega
      rcases ht with rfl|rfl <;> decide +kernel
  exact ⟨funext (fun v => (he (C v)).1),funext (fun v => (he (C v)).2.1),
    funext (fun v => (he (C v)).2.2)⟩
theorem require_two {C : I.Vertex → Color 2} (h0 : I.f (cellOf C 0) = true)
    (h1 : I.f (cellOf C 1) = true) (h2 : I.f (cup (cellOf C 0) (cellOf C 1)) = true) :
    I.allRequired (cellOf (completeColor C)) = true := by
  obtain ⟨he,hf,hg⟩ := two_cells C
  apply require_iff.mpr
  intro i
  have ht : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases ht with rfl|rfl|rfl
  · rwa [he]
  · rwa [hf]
  · rwa [hg,I.proper.symm]
end ConstrainedForest.Instance
