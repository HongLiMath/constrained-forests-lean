import GluedTree
/-! Preorder assembly of all local trees with stars at precisely the zero-distance tips. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}
open FG
variable {x y z : Fin n} {T G S : Graph (Fin n)} {e i : Edge (Fin n)}

def strand (u : Table n) (F : Branch n → Graph (Fin n)) (q : Branch n) :=
  F q ++ q.kids.flatMap (atTip u)
def frame (u : Table n) (B : Mask n) (L : Book n) (F : Branch n → Graph (Fin n)) :=
  atTip u B ++ L.flatMap (strand u F)


variable {F : Branch n → Graph (Fin n)} {D : Book n} {keep : Mask n → Bool}

theorem frame_node {f : Mask n → Book n} (hz : ¬ ZeroOn u q.top)
    (F : Branch n → Graph (Fin n)) :
    (frame u q.top (q::q.kids.flatMap f) F).Perm
      (F q ++ q.kids.flatMap fun A => frame u A (f A) F) := by
  have ht : atTip u q.top=[] := by rw [atTip,if_neg (mt flat_iff.mp hz)]
  simp only [frame,strand,ht,List.nil_append,List.flatMap_cons,List.flatMap_assoc,List.append_assoc]
  apply List.Perm.append_left
  exact weave _ _ _

theorem Layout.frame_tree (h : Layout (ZeroOn u) rule P L)
    (hz : ∀ q ∈ L, ¬ ZeroOn u q.top) (hf : ∀ q ∈ L, Connector q (F q)) :
    FG.Tree (verts P) (frame u P L F) := by
  induction h with
  | leaf ha ht =>
    simpa [frame] using tip_tree ha ht
  | @node q f hl _ _ ih =>
    apply FG.Tree.permute _ (frame_node (f:=f) (q:=q) (hz _ List.mem_cons_self) F).symm
    apply (hf _ List.mem_cons_self).attach hl
    intro A ha
    have he : ∀ r ∈ f A, r ∈ q::q.kids.flatMap f :=
      fun r hr => List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨A,ha,hr⟩)
    exact ih A ha (fun r hr => hz r (he _ hr)) (fun r hr => hf r (he _ hr))

theorem History.no_flat (h : History u P L) (hq : q ∈ L) : ¬ZeroOn u q.top := by
  obtain ⟨_,hl,hr⟩ := h.member _ hq
  obtain ⟨x,y,hx,hy,he⟩ := hr.attained hl
  exact fun hn => Rat.ne_of_gt hr.pos (he.symm.trans (hn x y hx hy))

theorem History.survivor (h : History u P L) (hr : Survives keep L r) :
    ¬ZeroOn u r.top := by
  obtain ⟨q,hq,_,rfl⟩ := hr
  exact h.no_flat (q:=q) hq

theorem frame_has (hq : q ∈ L) (he : e ∈ F q) (u : Table n) (B : Mask n) :
    e ∈ frame u B L F :=
  List.mem_append.mpr (.inr (List.mem_flatMap.mpr
    ⟨q,hq,List.mem_append.mpr (.inl he)⟩))

#print axioms Layout.frame_tree
end ConstrainedForest.Strata
