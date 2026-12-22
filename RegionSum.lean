import RegionBalance
/-! Active terms are unchanged under compression. No sign restriction is needed. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

theorem coincident_sum {α : Type} {S T : List α} {p : α → Bool}
    (hs : S.Nodup) (ht : T.Nodup) (h : ∀ x, p x = true → (x ∈ S ↔ x ∈ T))
    (f : α → Rat) : rs S (fun x => if p x then f x else 0) =
      rs T (fun x => if p x then f x else 0) := by
  classical
  let g := fun x y => if x=y ∧ p x=true then f x else 0
  have ha : ∀ U V : List α, V.Nodup → (∀ x, p x = true → x ∈ U → x ∈ V) →
      rs U (fun x => if p x then f x else 0) = rs U (fun x => rs V (g x)) := by
    intro U V hd he
    apply rs_congr
    intro x hx
    cases hp : p x with
    | false => simp [g,hp]
    | true =>
      rw [rs_single hd (he _ hp hx) (fun y _ hn => by simp [g,Ne.symm hn])]
      simp [g,hp]
  rw [ha S T ht (fun x hp => (h x hp).mp),ha T S hs (fun x hp => (h x hp).mpr),rs_swap]
  apply rs_congr
  intro x _
  apply rs_congr
  intro y _
  by_cases he : x=y
  · subst x; rfl
  · simp [g,he,Ne.symm he]

variable {D : Book n} {a : Mask n → Bool}

theorem History.regional_sum (d : History u P D) {f g : Branch n → Rat}
    (he : rs (regions P D a) g = rs D g) :
    rs (regions P D a) (fun q => if a q.top then f q else g q) =
      rs D (fun q => if a q.top then f q else g q) := by
  have hh := coincident_sum (p:=fun q => a q.top) (d.regional a).unique d.unique
    (fun _ hx => d.unchanged hx) (fun q => f q-g q)
  have ht : (fun q => if a q.top then f q else g q) =
      fun q => (if a q.top then f q-g q else 0)+g q := by
    funext q
    split <;> grind
  rw [ht,rs_add,rs_add,hh,he]
end ConstrainedForest.Strata
