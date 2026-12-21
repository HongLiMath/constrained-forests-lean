import LayerSum
import CollapseRank
import ThroughHub
/-! Exact tree drop under pair and triple purchases. -/
set_option autoImplicit false
namespace ConstrainedForest.Kruskal
variable {n : Nat} {P : BSet (Fin n)} {d e : Table n} {a b c : Fin n}
def fees (P : BSet (Fin n)) (d : Table n) := (run P d).map Merge.p

theorem fees_nonneg (h : Nonneg P d) : ∀ z ∈ fees P d, 0 ≤ z := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  exact fee_nonneg h p hp

theorem fee_total (P : BSet (Fin n)) (d : Table n) : rs (fees P d) id = mst P d := by
  rw [fees,rs_map]
  rfl

theorem fee_count (d : Table n) (hn : ∃ i, P i = true) (s : Rat) :
    (level P d s).rank P = 1 + tailCount (fees P d) s := by
  rw [level_rank P d hn,tailCount,fees,rs_map]

theorem Ready.drop (h : Ready P d) (ha : P a = true) (hb : P b = true) :
    mst P d = mst P (collapsed d a b) + bott P d a b := by
  have hd : ∀ t ∈ bott P d a b :: fees P (collapsed d a b), 0 ≤ t := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact bott_nonneg h.nn ha hb
    · exact fees_nonneg (h.after ha hb).nn _ ht
  have he : ∀ s, 0 < s →
      tailCount (fees P d) s = tailCount (bott P d a b::fees P (collapsed d a b)) s := by
    intro s hs
    have h1 := h.rank_collapse ha hb hs
    rw [fee_count _ ⟨a,ha⟩,fee_count _ ⟨a,ha⟩] at h1
    change tailCount (fees P d) s =
      ind (decide (s ≤ bott P d a b)) + tailCount (fees P (collapsed d a b)) s
    grind
  have hh := equal_distribution (fees_nonneg h.nn) hd he
  rw [rs_cons,fee_total,fee_total,Rat.add_comm] at hh
  exact hh

theorem root_mono (hn : Nonneg P d) (he : ∀ x y, P x = true → P y = true → e x y ≤ d x y) :
    root P e ≤ root P d := by
  apply last_le (root_bounds hn).1
  intro q hq
  have h := (run_spec P e).valid q hq
  apply Classical.byContradiction
  intro hc
  have hs : ∀ p ∈ run P d, q.B.cell q.a p.a = q.B.cell q.a p.b := by
    intro p hp
    have hk := (run_spec _ _).valid p hp
    cases hx : q.B.cell p.a p.b with
    | true => exact q.B.stable_cell _ _ _ hx
    | false =>
      have hl := Rat.le_trans (h.min _ _ hk.left hk.right hx) (he _ _ hk.left hk.right)
      rw [← hk.fee] at hl
      exact False.elim (hc (Rat.le_trans hl ((root_bounds hn).2 p hp)))
  have hx := (run_spec P d).spans (Blocks.identity_stable _) hs _ _ h.left h.right
  rw [q.B.refl,h.fresh] at hx
  contradiction

def tripleDrop (P : BSet (Fin n)) (d : Table n) (a b c : Fin n) :=
  bott P d a b + least (bott P d a c) (bott P d b c)

theorem Ready.triple (h : Ready P d) (ha : P a = true) (hb : P b = true) (hc : P c = true) :
    mst P d = mst P (collapsed (collapsed d a b) a c) + tripleDrop P d a b c := by
  rw [h.drop ha hb,(h.after ha hb).drop ha hc,h.bott_collapse ha hb hc,tripleDrop]
  grind

theorem triple_ge (hn : Nonneg P d) (ha : P a = true) (hb : P b = true) (hc : P c = true)
    {u : Rat} (h1 : u ≤ bott P d a c) (h2 : u ≤ bott P d b c) :
    0 ≤ tripleDrop P d a b c ∧ bott P d a b+u ≤ tripleDrop P d a b c := by
  have := bott_nonneg hn ha hb
  have := least_bound (bott_nonneg hn ha hc) (bott_nonneg hn hb hc)
  have := least_bound h1 h2
  unfold tripleDrop
  grind

end ConstrainedForest.Kruskal
#print axioms ConstrainedForest.Kruskal.Ready.triple
