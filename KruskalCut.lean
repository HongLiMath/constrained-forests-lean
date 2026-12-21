import Kruskal
/-! Threshold partitions of a Kruskal run. Their description by
stable cuts does not depend on the order used to process ties. -/
set_option autoImplicit false
namespace ConstrainedForest.Kruskal
variable {n : Nat}
def Free (P : BSet (Fin n)) (d : Table n) (s : Rat) (X : BSet (Fin n)) : Prop :=
  ∀ a b, P a = true → P b = true → d a b < s → X a = X b

def prefixAt (s : Rat) : Group n → Log n → Group n
  | B, [] => B
  | B, q::qs => if q.p < s then prefixAt s q.next qs else B
def level (P : BSet (Fin n)) (d : Table n) (s : Rat) :=
  prefixAt s (start n) (run P d)

def Nonneg (P : BSet (Fin n)) (d : Table n) : Prop :=
  ∀ a b, P a = true → P b = true → 0 ≤ d a b

namespace Chain
variable {P : BSet (Fin n)} {d : Table n} {B : Group n} {qs : Log n} (h : Chain P d B qs)
include h
theorem valid : ∀ q ∈ qs, Least P d q := by
  induction h with
  | stop => simp
  | @step q qs he _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact he
    · exact ih _ hp

theorem nested : ∀ q ∈ qs, B.refines q.B := by
  induction h with
  | stop => simp
  | @step q qs he _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact fun _ _ h => h
    · exact fun _ _ h => ih p hp _ _ (q.B.refines_join q.a q.b _ _ h)

theorem lower {r : Rat}
    (hr : ∀ x y, P x = true → P y = true → B.cell x y = false → r ≤ d x y) :
    ∀ q ∈ qs, r ≤ q.p := by
  intro q hq
  have he := h.valid q hq
  rw [he.fee]
  apply hr _ _ he.left he.right
  cases hl : B.cell q.a q.b with
  | false => rfl
  | true => have := h.nested q hq _ _ hl; rw [he.fresh] at this; contradiction

theorem threshold (s : Rat) (X : BSet (Fin n)) :
    (prefixAt s B qs).stable X ↔ B.stable X ∧ Free P d s X := by
  induction h with
  | stop hf =>
    rw [prefixAt]
    exact ⟨fun hs => ⟨hs,fun a b ha hb _ => hs a b (hf a b ha hb)⟩,And.left⟩
  | @step q qs he _ ih =>
    rw [prefixAt]
    split
    next hc =>
      rw [ih,Merge.next,Blocks.stable_join]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
        ⟨⟨h.1,h.2 _ _ he.left he.right (he.fee ▸ hc)⟩,h.2⟩⟩
    next hc =>
      refine ⟨fun hs => ⟨hs,?_⟩,And.left⟩
      intro a b ha hb hd
      cases hv : q.B.cell a b with
      | true => exact hs _ _ hv
      | false => exact False.elim (hc (le_lt (he.min _ _ ha hb hv) hd))

theorem length_eq (hn : ∃ a, P a = true) : B.rank P = (qs.length:Rat) + 1 := by
  induction h with
  | @stop B hf =>
    obtain ⟨a,ha⟩ := hn
    rw [B.rank_one ha (fun _ hu => hf _ _ ha hu)]
    simp
  | @step q qs he _ ih =>
    rw [q.B.rank_join he.left he.right he.fresh,List.length_cons,Rat.natCast_add,
      Rat.natCast_ofNat,← ih]
    rfl

theorem rank_at (hn : ∃ a, P a = true) (s : Rat) :
    (prefixAt s B qs).rank P =
      1 + rs qs (fun q => ind (decide (s ≤ q.p))) := by
  induction h with
  | @stop B hf =>
    obtain ⟨a,ha⟩ := hn
    rw [prefixAt,B.rank_one ha (fun _ hu => hf _ _ ha hu)]
    simp
  | @step q qs he ht ih =>
    rw [prefixAt,rs_cons]
    split
    next hc => simpa [Rat.not_le.mpr hc] using ih
    next hc =>
      have hg : ∀ p ∈ qs, s ≤ p.p := by
        apply ht.lower
        intro a b ha hb hd
        have hh : q.B.cell a b = false := by
          cases hy : q.B.cell a b with
          | false => rfl
          | true =>
            have hv : q.next.cell a b = true := q.B.refines_join _ _ _ _ hy
            rw [hd] at hv; contradiction
        exact Rat.le_trans (Rat.not_lt.mp hc) (he.min _ _ ha hb hh)
      rw [rs_congr (g:=fun _ => 1) (fun p hp => by simp [hg p hp]),rs_const,
        q.B.rank_join he.left he.right he.fresh]
      have hh : (q.B.join q.a q.b).rank P = (qs.length:Rat)+1 := ht.length_eq hn
      rw [hh,decide_eq_true (Rat.not_lt.mp hc),ind_true]
      grind
end Chain

theorem level_free (P : BSet (Fin n)) (d : Table n) (s : Rat) (X : BSet (Fin n)) :
    (level P d s).stable X ↔ Free P d s X := by
  rw [level,(run_spec P d).threshold]
  exact ⟨And.right,fun h => ⟨Blocks.identity_stable X,h⟩⟩

theorem level_rank (P : BSet (Fin n)) (d : Table n) (hn : ∃ a, P a = true) (s : Rat) :
    (level P d s).rank P = 1 + rs (run P d) (fun q => ind (decide (s ≤ q.p))) :=
  (run_spec P d).rank_at hn s

end ConstrainedForest.Kruskal
