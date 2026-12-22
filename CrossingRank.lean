import QuotientParts
/-! Exact crossing capacity of every partition coarser than the
children. The labels of links may be arbitrary, and may repeat. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Planar BSet Kruskal Off
variable {n : Nat} {P : Mask n} {α : Type} {B D : Group n}

structure Ends (n : Nat) (α : Type) where
  left : α → Fin n
  right : α → Fin n

namespace Ends
variable (E : Ends n α) (P : Mask n) (B : Group n) (xs : List α)
def openEdge (e : α) := !(B.cell (E.left e) (E.right e))
def merge (e : α) := B.join (E.left e) (E.right e)
def supported := ∀ e ∈ xs, P (E.left e) = true ∧ P (E.right e) = true
def connects := ∀ D : Group n, B.refines D → ¬One P D → ∃ e ∈ xs, E.openEdge D e = true
def tree := E.supported P xs ∧ E.connects P B xs ∧ (xs.length:Rat)+1 = B.rank P
def between (f : α → Rat) := rs xs (fun e => f e * ind (E.openEdge B e))
end Ends

theorem Strata.Branch.Legal.owns_iff {q : Branch n} (hl : q.Legal) (x y : Fin n) :
    q.owns (some x) (some y) = true ↔
      q.top x = true ∧ q.top y = true ∧ q.classes.cell x y = false := by
  rw [q.classes_eq]
  constructor
  · intro he
    obtain ⟨a,b,A,C,ha,hb,ha',hc',hd,hx,hy⟩ := hl.endpoints he
    have := Option.some.inj ha; subst a
    have := Option.some.inj hb; subst b
    exact ⟨hl.below _ ha' _ hx,hl.below _ hc' _ hy,Bool.eq_false_iff.mpr
      (fun hh => hd (hl.same_set ha' hc' hx hy hh))⟩
  · rintro ⟨hx,hy,hd⟩
    obtain ⟨A,ha,hx'⟩ := hl.covers _ hx
    obtain ⟨C,hc,hy'⟩ := hl.covers _ hy
    refine hl.owns_of ha hc ?_ hx' hy'
    rintro rfl
    exact Bool.noConfusion (hd.symm.trans (hl.together ha hx' hy'))

theorem Strata.partition_lower {G : Near.Graph n} {T : Mask n} (hg : Near.Suitable T G)
    (hs : sub P T) (hd : ¬ One P D) :
    2*(D.rank P-1) ≤ 2*Strata.load G (D.quotientBranch P) + Strata.excess G P := by
  have hl := Blocks.quotient_legal hd
  have he := load_eq G hl
  rw [D.quotient_rank P] at he
  have ht : 0 ≤ income G (D.quotientBranch P) := income_nn hg hs hl
  change 2*Strata.load G (D.quotientBranch P) =
    2*(D.rank P-1) + (income G (D.quotientBranch P) - Strata.excess G P) at he
  grind

namespace Instance.TrailSystem
variable {I : Instance} {q : Branch I.n} {D : Group I.n}
    (H : I.TrailSystem) (d : Table I.n) (M : Engine I)

def ends : Ends I.n (Link I) :=
  ⟨fun e => e.src.getD M.root,fun e => e.dst.getD M.root⟩

theorem end_info {e : Link I} (hl : q.Legal) (he : e.localAt q = true) :
    e.src = some ((ends M).left e) ∧ e.dst = some ((ends M).right e) ∧
    q.top ((ends M).left e) = true ∧ q.top ((ends M).right e) = true ∧
    (ends M).openEdge q.classes e = true := by
  obtain ⟨x,y,_,_,hx,hy,_⟩ := hl.endpoints he
  unfold Link.localAt at he
  rw [hx,hy] at he
  obtain ⟨ht,hu,hv⟩ := (hl.owns_iff _ _).mp he
  rw [q.classes_eq] at hv
  simp [ends,hx,hy,ht,hu,Ends.openEdge,hv]

theorem local_support (hl : q.Legal) :
    (ends M).supported q.top (H.localList d M q) := by
  intro e he
  obtain ⟨_,_,ha,hb,_⟩ := end_info M hl (List.mem_filter.mp he).2
  exact ⟨ha,hb⟩

theorem quotient_edge (hl : q.Legal) (hd : ¬ One q.top D)
    (hc : q.classes.refines D) (e : Link I) :
    (D.quotientBranch q.top).owns e.src e.dst =
      (e.localAt q && (ends M).openEdge D e) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true]
  constructor
  · intro hh
    obtain ⟨x,y,_,_,hx,hy,_⟩ := (Blocks.quotient_legal hd).endpoints hh
    rw [hx,hy] at hh
    obtain ⟨ha,hb,he⟩ := (Blocks.quotient_owns hd).mp hh
    have ht : q.classes.cell x y = false := Bool.eq_false_iff.mpr fun hu =>
      Bool.noConfusion (he.symm.trans (hc _ _ hu))
    rw [Link.localAt,hx,hy]
    exact ⟨(hl.owns_iff _ _).mpr ⟨ha,hb,ht⟩,by simp [ends,Ends.openEdge,hx,hy,he]⟩
  · rintro ⟨he,hf⟩
    obtain ⟨hx,hy,ha,hb,_⟩ := end_info M hl he
    rw [hx,hy]
    exact (Blocks.quotient_owns hd).mpr ⟨ha,hb,by simpa only [Ends.openEdge,Bool.not_eq_true'] using hf⟩

theorem crossing_load (hl : q.Legal) (hd : ¬ One q.top D) (hc : q.classes.refines D) :
    (ends M).between D (H.localList d M q) (Link.rate H) =
    Strata.load (H.market d M) (D.quotientBranch q.top) := by
  rw [Ends.between,localList,rs_filter,Strata.load,← H.spend_eval]
  apply rs_congr
  intro e _
  dsimp only
  rw [quotient_edge M hl hd hc]
  cases e.localAt q <;> simp

variable {H d M} {y : I.Point}
theorem Placed.partition_bound (h : H.Placed d y) (hm : H.Ready M)
    (hl : q.Legal) (hs : sub q.top H.P) (hc : q.classes.refines D) (hd : ¬ One q.top D) :
    2*(D.rank q.top-1) ≤ 2*(ends M).between D (H.localList d M q) (Link.rate H) +
      Strata.excess (H.market d M) q.top := by
  rw [H.crossing_load d M hl hd hc]
  exact partition_lower (h.market_ok hm) hs hd
end Instance.TrailSystem
end ConstrainedForest
