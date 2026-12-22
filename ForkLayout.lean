import RekeyLayout
/-! Unary spans are kept as leaves. Binary forks preserve the given price. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

def fan (p : Rat) (V : List (Mask n)) : Book n :=
  if 2 ≤ V.length then [⟨unite V,V,p⟩] else []

def forkAt (p : Rat) (P A B : Mask n) (L R : Book n) : Book n :=
  ⟨P,[A,B],p⟩ :: (L++R)

theorem Layout.forkAt (hd : Division P [A,B]) (hr : rule ⟨P,[A,B],p⟩)
    (ha : Layout tip rule A L) (hb : Layout tip rule B R) :
    Layout tip rule P (Strata.forkAt p P A B L R) := by
  have hh : Branch.Legal ⟨P,[A,B],p⟩ := ⟨hd,by simp⟩
  have ht : ∀ x ∈ [(A,L),(B,R)], Layout tip rule x.1 x.2 := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact ha
    · exact hb
  simpa only [Strata.forkAt,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
    Layout.assemble (key:=Prod.fst) (f:=Prod.snd) hh hr rfl ht

theorem Layout.sole (hl : q.Legal) (hr : rule q) (ht : ∀ A ∈ q.kids, tip A) :
    Layout tip rule q.top [q] := by
  have hh := Layout.node (f:=fun _ => []) hl hr
    (tip:=tip) (fun A ha => Layout.leaf (hl.live _ ha) (ht _ ha))
  have hz : q.kids.flatMap (fun _ => ([] : Book n)) = [] := by
    induction q.kids with
    | nil => rfl
    | cons D T ih => rw [List.flatMap_cons,ih,List.nil_append]
  rw [hz] at hh
  exact hh

theorem Layout.fan (hd : Division (unite V) V) (hn : ∃ A, A ∈ V)
    (hr : 2 ≤ V.length → rule ⟨unite V,V,p⟩) (ht : ∀ A ∈ V, tip A) :
    Layout tip rule (unite V) (Strata.fan p V) := by
  unfold Strata.fan
  split
  next he => exact Layout.sole ⟨hd,he⟩ (hr he) ht
  next he =>
    obtain ⟨A,ha⟩ := hn
    cases V with
    | nil => simp at ha
    | cons D V =>
      cases V with
      | cons => simp at he
      | nil =>
        rw [unite_single]
        exact Layout.leaf (hd.live _ (by simp)) (ht _ (by simp))
end ConstrainedForest.Strata
