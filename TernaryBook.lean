import ThreePieces
/-! The recursive construction needs a leaf and two smaller subtrees at each pivot. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open Planar BSet FG Strata
variable {n : Nat} {P A B D : Mask n} {V S U W : List (Mask n)} {G : FG.Graph (Mask n)}
    {L R : Book n} {p e t : Rat} {w : Mask n → Mask n → Rat} {h : Mask n → Rat}
    {tip ok : Mask n → Prop} {rule : Branch n → Prop} {q : Branch n} {k : Nat}

def ternary (p : Rat) (P A B D : Mask n) (L R : Book n) : Book n :=
  ⟨P,[A,B,D],p⟩ :: (L++R)

theorem ternary_layout (hd : Division P [A,B,D]) (hr : rule ⟨P,[A,B,D],p⟩)
    (ha : tip A) (hb : Layout tip rule B L) (hc : Layout tip rule D R) :
    Layout tip rule P (ternary p P A B D L R) := by
  have hh : Branch.Legal ⟨P,[A,B,D],p⟩ := ⟨hd,by simp⟩
  have ht : ∀ x ∈ [(A,[]),(B,L),(D,R)], Layout tip rule x.1 x.2 := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact Layout.leaf (hd.live A (by simp)) ha
    · exact hb
    · exact hc
  simpa only [ternary,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append] using
    Layout.assemble (key:=Prod.fst) (f:=Prod.snd) hh hr rfl ht

def trim (p : Rat) (G : FG.Graph (Mask n)) : Nat → List (Mask n) → Book n
  | 0,_ => []
  | k+1,S =>
    if S.length ≤ 21 then fan p S else
    match pivot G S with
    | none => []
    | some A =>
      let U := firstSide (without S A) G
      let W := otherSide (without S A) G
      ternary p (unite S) A (unite U) (unite W) (trim p G k U) (trim p G k W)

structure Capped (p : Rat) (k : Nat) (ok : Mask n → Prop) (q : Branch n) : Prop where
  price : q.p=p
  bound : q.kids.length ≤ k
  parent : ok q.top
  children : ∀ A ∈ q.kids, ok A
end ConstrainedForest.Cuts
