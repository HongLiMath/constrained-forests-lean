import Proportional
/-! At a binary merger every internal occurrence spans, so exact
proportional selection suffices. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Strata Planar BSet

theorem Ends.binary {n : Nat} {α : Type} {P : Mask n} {B : Group n}
    {E : Ends n α} {e : α} (ha : P (E.left e) = true) (hb : P (E.right e) = true)
    (he : E.openEdge B e = true) (h : B.rank P = 2) : E.tree P B [e] := by
  have hr : B.rank P = (E.merge B e).rank P + 1 :=
    B.rank_join ha hb (Ends.fresh_iff.mp he)
  have ho : One P (E.merge B e) := by
    apply Classical.byContradiction
    intro hh
    have := Blocks.two_rank hh
    grind
  have hd : E.connects P (E.merge B e) [] :=
    fun _ hf hn => False.elim (hn (one_after ho hf))
  refine ⟨?_,hd.prepend,by rw [h]; exact (by decide +kernel : ((1:Nat):Rat)+1=2)⟩
  intro i hi
  rw [List.mem_singleton] at hi
  subst i; exact ⟨ha,hb⟩

theorem binary_rate {m a : Rat} (ha : 0 ≤ a) (hb : a < 1) (he : 1-a/2 ≤ m) :
    0 < m ∧ 1/m ≤ liftRate a := by
  obtain ⟨h1,h2,h3,_⟩ := lift_value ha hb
  have hm := lt_le h1 he
  refine ⟨hm,Rat.le_of_mul_le_mul_right ?_ hm⟩
  rw [inv_right hm,← h3]
  exact Rat.mul_le_mul_of_nonneg_left he (Rat.le_of_lt h2)

theorem binary_load {n : Nat} {G : Near.Graph n} {P : Mask n} {q : Branch n} {a : Rat}
    (hg : Near.Suitable P G) (hs : sub q.top P) (hl : q.Legal)
    (hk : q.k = 2) (ht : Strata.excess G q.top ≤ a)
    (hc : ∀ A ∈ q.kids, Strata.excess G A ≤ a) :
    1-a/2 ≤ Strata.load G q ∧ Strata.load G q ≤ 1+a ∧ gap (Strata.load G q) 1 ≤ a := by
  have hw := load_eq G hl
  rw [hk] at hw
  have hn := excess_nn hg hs hl.nonempty
  have hx := income_nn hg hs hl
  have hu : income G q ≤ 2*a := by
    have he := rs_mono hc
    rw [rs_const] at he
    rw [← hk]
    exact he
  have := twice_half a
  rw [gap_le]; grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n)
def proportional := Law.singles (H.localList d M q) (Link.rate H)
variable {H d M q} {y : I.Point} {a : Rat}

theorem Placed.local_nn (h : H.Placed d y) (hm : H.Ready M) (q : Branch I.n) :
    Nonnegative (H.localList d M q) (Link.rate H) :=
  fun _ he => rate_nn h hm (List.mem_filter.mp he).1

theorem Placed.binary_packing (h : H.Placed d y) (hm : H.Ready M) (hl : q.Legal)
    (hs : sub q.top H.P) (hk : q.k = 2) (ha : 0 ≤ a) (hb : a < 1)
    (ht : Strata.excess (H.market d M) q.top ≤ a)
    (hc : ∀ A ∈ q.kids, Strata.excess (H.market d M) A ≤ a) :
    (ends M).Packed q.top q.classes (H.localList d M q) (H.scaledRate a)
      (H.proportional d M q) := by
  have h1 := binary_rate ha hb (binary_load (h.market_ok hm) hs hl hk ht hc).1
  rw [← H.local_load d M q] at h1
  have hw := h.local_nn hm q
  refine ⟨(Law.proportional_valid hw h1.1).push (fun a => [a]),?_,Law.singles_capacity hw h1.2,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have he := (Law.proportional_mem.mp hj).1
    obtain ⟨_,_,hx,hy,hf⟩ := end_info M hl (List.mem_filter.mp he).2
    refine ⟨by simp,?_,Ends.binary hx hy hf (hl.rank_eq.trans hk)⟩
    intro e he'
    have heq : e=j.val := List.mem_singleton.mp he'
    exact heq ▸ he
  · rw [proportional,Law.singles,Law.push,List.length_map]
    exact Nat.le_succ_of_le (Law.proportional_count _ _)

end Instance.TrailSystem
end ConstrainedForest
