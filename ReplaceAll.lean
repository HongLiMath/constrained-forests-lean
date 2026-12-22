import GraftTree
/-! Simultaneous substitution at nested mergers. All sums match the concatenated records. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

variable {D : Branch n → Book n}

theorem Layout.replace_exists (h : Layout tip rule B L)
    (hd : ∀ q ∈ L, Layout (fun A => A ∈ q.kids) rule' q.top (D q)) :
    ∃ R, Layout tip rule' B R ∧ ∀ f : Branch n → Rat, rs R f = rs (L.flatMap D) f := by
  induction h with
  | leaf ha ht => exact ⟨[],Layout.leaf ha ht,fun _ => rfl⟩
  | @node q g hl _ _ ih =>
    have hi : ∀ A ∈ q.kids, ∃ K, Layout tip rule' A K ∧
        ∀ f : Branch n → Rat, rs K f = rs ((g A).flatMap D) f :=
      fun A ha => ih A ha fun _ hx => hd _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨A,ha,hx⟩))
    obtain ⟨G,hG⟩ := choose_books hi
    obtain ⟨R,ht,hs⟩ := Layout.graft (F:=G) hl.toDivision (hd q List.mem_cons_self)
      (fun A ha => (hG _ ha).1)
    refine ⟨R,ht,?_⟩
    intro f
    rw [hs,hl.tip_top,List.flatMap_cons,rs_append,rs_flat,rs_flat]
    exact congrArg (rs (D q) f + ·) (rs_congr fun A ha => by rw [(hG A ha).2,rs_flat])

theorem History.replace_exists (h : History u P L) (hd : ∀ q ∈ L, Refinement q (D q)) :
    ∃ R, History u P R ∧ ∀ f : Branch n → Rat, rs R f = rs (L.flatMap D) f :=
  Layout.replace_exists h fun q hq =>
    (hd q hq).change fun _ hr _ => (hd q hq).level (h.member _ hq).2.2 hr
end ConstrainedForest.Strata
