import StripMetric
/-! The purchases together with the terminal tree give a genuine trial. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet Kruskal
theorem Kruskal.Chain.spans {n : Nat} {P : BSet (Fin n)} {d : Table n}
    {B : Group n} {qs : Log n} (h : Chain P d B qs)
    {X : BSet (Fin n)} (hb : B.stable X) (hs : ∀ q ∈ qs, X q.a = X q.b) :
    ∀ x y, P x = true → P y = true → X x = X y := by
  induction h with
  | stop ho => exact fun x y hx hy => hb _ _ (ho _ _ hx hy)
  | @step q qs hl ht ih =>
    exact ih ((q.B.stable_join q.a q.b X).mpr ⟨hb,hs q List.mem_cons_self⟩)
      (fun p hp => hs p (List.mem_cons_of_mem _ hp))

namespace Instance
variable {I : Instance}
namespace Space
def tree (S : I.Space) (C : I.Chart) :=
  I.unionEdges (run S.P C.d) (fun q => C.road q.a q.b)
def trial (S : I.Space) (C : I.Chart) (F : I.Edges) := cup F (S.tree C)
namespace Sound
variable {S : I.Space} {C : I.Chart} {F : I.Edges} (h : S.Sound C F)
include h
theorem trial_support (hs : sub F S.M) : sub (S.trial C F) S.M := by
  apply sub_cup hs
  intro e he
  obtain ⟨q,hq,he'⟩ := I.union_mem.mp he
  have hl := (run_spec S.P C.d).valid q hq
  exact h.support (h.included _ hl.left) (h.included _ hl.right) _ he'

theorem tree_price : I.cost (S.tree C) ≤ mst S.P C.d := by
  apply Rat.le_trans (I.union_cost _ _)
  apply rs_mono
  intro q hq
  have hl := (run_spec S.P C.d).valid q hq
  rw [hl.fee]
  exact h.length (h.included _ hl.left) (h.included _ hl.right)

theorem trial_price : I.cost (S.trial C F) ≤ I.cost F + mst S.P C.d :=
  Rat.le_trans (I.cost_union _ _) (Rat.add_le_add_left.mpr h.tree_price)

theorem trial_spans {X : I.Cut} (hx : I.misses (S.trial C F) X) :
    ∀ a b, S.P a = true → S.P b = true → X a = X b := by
  apply (run_spec S.P C.d).spans (Blocks.identity_stable X)
  intro q hq
  have hl := (run_spec S.P C.d).valid q hq
  have hs : sub (cup F (C.road q.a q.b)) (S.trial C F) := by
    apply sub_cup (inl_sub _ _)
    exact sub_trans (I.union_contains (F:=fun p : Merge I.n => C.road p.a p.b) hq) (inr_sub _ _)
  exact (I.links_iff _ _ _).mp
    (I.links_sub hs (h.path (h.included _ hl.left) (h.included _ hl.right))) X hx
end Sound
end Space

namespace Site.Focus
variable {w : I.Site} {v : I.Vertex} {b : I.Batch} (h : w.Focus v b)
include h
theorem spanning_satisfies {F : I.Edges}
    (hF : ∀ X, I.misses F X → ∀ a c,
      w.localTerm v a = true → w.localTerm v c = true → X a = X c) :
    w.satisfies v F := by
  intro X hX
  obtain ⟨a,_,ha,_⟩ := h.pair
  have he : I.f (cap (w.strip v) X) = I.f (fun u => w.strip v u && X a) := by
    apply I.proper.trace_congr
    intro u hu
    cases hk : w.strip v u with
    | false => simp [cap,hk]
    | true =>
      have ht : w.localTerm v u = true := (I.trace_in _ _).mpr ⟨hk,hu⟩
      simp [cap,hk,hF X hX _ _ ht ha]
  rw [he]
  cases hx : X a with
  | true => simpa using h.toNarrow.strip_zero v
  | false => simpa [nil] using I.proper.empty

theorem tree_test {C : I.Chart} {F : I.Edges} (hs : sub F (w.available v))
    (hc : (w.space v).Sound C F) (hm : (w.space v).trial C F ∈ b.trials) :
    w.incumbent v b ≤ I.cost F + mst (w.localTerm v) C.d :=
  Rat.le_trans (h.actual_comparison hm
    (h.spanning_satisfies (fun _ hx => hc.trial_spans hx)) (hc.trial_support hs)) hc.trial_price

theorem mst_lower (hm : (w.space v).trial (w.space v).original nil ∈ b.trials) :
    w.incumbent v b ≤ mst (w.localTerm v) (w.space v).original.d := by
  have ht := h.tree_test (by intro _ he; contradiction) ((w.space v).init h.space_ok) hm
  rw [← I.price_actual,I.zero_price,Rat.zero_add] at ht
  exact ht
end Site.Focus
end Instance
end ConstrainedForest
