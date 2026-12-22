import WeakSet
/-! An explicit two-node substitution and preservation of the degree bounds. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open Planar BSet FG Strata
variable {n : Nat} {P A B D : Mask n} {V S U W : List (Mask n)} {G : FG.Graph (Mask n)}
    {L R : Book n} {p e t : Rat} {w : Mask n → Mask n → Rat} {h : Mask n → Rat}
    {tip ok : Mask n → Prop} {rule : Branch n → Prop} {q : Branch n} {k : Nat}

variable {z b : Rat} {K : Nat}

theorem split_layout (hl : q.Legal) (hs : Subfamily q.kids S) (hm : 2 ≤ S.length)
    (ht : (⟨q.top,shrink q.kids S,q.p⟩ : Branch n).Legal)
    (hr : rule ⟨q.top,shrink q.kids S,q.p⟩) (hu : rule (onSet q.p S)) :
    Layout (fun A => A ∈ q.kids) rule q.top [⟨q.top,shrink q.kids S,q.p⟩,onSet q.p S] := by
  let f := fun A => if A=unite S then [onSet q.p S] else []
  have hh : (removePath q.kids S).flatMap f=[] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro A ha
    exact if_neg ((List.nodup_append.mp ht.unique).2.2 _ ha _ List.mem_cons_self)
  have hf : (shrink q.kids S).flatMap f=[onSet q.p S] := by
    rw [shrink,List.flatMap_append,hh]
    simp [f]
  rw [←show (⟨q.top,shrink q.kids S,q.p⟩ : Branch n) :: (shrink q.kids S).flatMap f =
    [⟨q.top,shrink q.kids S,q.p⟩,onSet q.p S] by rw [hf]]
  refine Layout.node (f:=f) ht hr ?_
  intro A ha
  dsimp [f]
  split
  next he =>
    rw [he]
    exact Layout.sole (q:=onSet q.p S) ⟨hl.limit hs,hm⟩ hu hs.incl
  next he =>
    have hx := (List.mem_append.mp ha).resolve_right (fun h => he (List.mem_singleton.mp h))
    exact Layout.leaf (ht.live _ ha) (mem_removePath.mp hx).1

def bounded (h : Mask n → Rat) (t : Rat) (A : Mask n) := h A ≤ 2+t

theorem split_capped (hl : q.Legal) (hd : Capped p K (bounded h t) q) :
    Layout (fun A => A ∈ q.kids) (Capped p K (bounded h t)) q.top (splitOnce h t q) := by
  rw [splitOnce]
  split
  next => exact Layout.sole hl hd (fun _ ha => ha)
  next S he =>
    obtain ⟨hs,hm,hk,hu⟩ := weak_found hl.unique he
    obtain ⟨ha,hb⟩ := shrink_many hl.unique hs hm hk
    have hn := List.exists_mem_of_ne_nil S (by intro he;rw [he] at hm;contradiction)
    refine split_layout hl hs hm ⟨shrink_division hl.toDivision hs hn,ha⟩
      ⟨hd.price,Nat.le_trans (Nat.le_of_lt hb) hd.bound,hd.parent,?_⟩
      ⟨hd.price,Nat.le_trans (Nat.le_of_lt hk) hd.bound,hu,fun _ hx => hd.children _ (hs.incl _ hx)⟩
    intro A ha
    rcases List.mem_append.mp ha with hx|hx
    · exact hd.children _ (mem_removePath.mp hx).1
    · rw [List.mem_singleton.mp hx]; exact hu
end ConstrainedForest.Cuts
