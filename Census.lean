import Hierarchy
/-! Threshold ranks identify the number of mergers at each price.
The same identities hold after any number of tied refinements. -/
set_option autoImplicit false
namespace ConstrainedForest
open Planar BSet Kruskal
variable {n : Nat} {P B : Mask n} {u d : Table n} {L : Strata.Book n}
    {D : Group n} {qs : Log n} {g : Rat → Rat}

namespace Kruskal
def changeFee (g : Rat → Rat) (q : Merge n) : Merge n := {q with p := g q.p}
def changeTable (g : Rat → Rat) (d : Table n) : Table n := fun x y => g (d x y)

theorem Chain.reprice (h : Chain P d D qs) (hd : Nonneg P d) (hg : MonoOn g) :
    Chain P (changeTable g d) D (qs.map (changeFee g)) := by
  induction h with
  | stop hc => exact .stop hc
  | @step q qs hq _ ih =>
    have he : 0 ≤ q.p := by rw [hq.fee]; exact hd _ _ hq.left hq.right
    exact .step (q:=changeFee g q) ⟨hq.left,hq.right,hq.fresh,congrArg g hq.fee,
      fun x y hx hy hxy => hg _ _ he (hq.min _ _ hx hy hxy)⟩ ih

theorem first_changed (hg : g 0 = 0) (a b : Fin n) :
    first a b (qs.map (changeFee g)) = g (first a b qs) := by
  induction qs with
  | nil => exact hg.symm
  | cons q qs ih =>
    simp only [List.map_cons,first,changeFee,Merge.next,ih]
    split
    · exact hg.symm
    split <;> rfl

theorem repriced_rank (h : Strata.Live P) (hd : Nonneg P d)
    (hg : MonoOn g) (hz : g 0 = 0) {s : Rat} (hs : 0 < s) :
    ∃ D : Group n, (∀ x y, P x = true → P y = true →
      (D.cell x y = true ↔ g (bott P d x y) < s)) ∧
      D.rank P = 1 + rs (run P d) (fun q => ind (decide (s ≤ g q.p))) := by
  have he := (run_spec P d).reprice hd hg
  refine ⟨_,?_,by simpa only [rs_map,changeFee] using he.rank_at h s⟩
  intro x y hx hy
  rw [he.threshold_iff hx hy hs,first_changed hz,bott_eq]
end Kruskal

namespace Strata
def Upper (F : Rat → Bool) := F 0 = false ∧
  ∀ x y, 0 ≤ x → x ≤ y → F x = true → F y = true
variable {F : Rat → Bool}

theorem history_rank (h : History u B L) (hf : Upper F) (hu : Nonneg B u)
    (hd : ∀ x y, B x = true → B y = true → (D.cell x y = true ↔ F (u x y) = false)) :
    D.rank B = 1 + rs L (fun q => (q.k-1)*ind (F q.p)) := by
  induction h with
  | @leaf A ha ht =>
    obtain ⟨a,ha⟩ := ha
    rw [D.rank_one ha (fun x hx => (hd _ _ ha hx).mpr (by rw [ht _ _ ha hx,hf.1]))]
    simp
  | @node q f hl hr hs ih =>
    cases he : F q.p with
    | false =>
      obtain ⟨a,ha⟩ := hl.nonempty
      have hv : ∀ x y, q.top x = true → q.top y = true → D.cell x y = true :=
        fun x y hx hy => (hd _ _ hx hy).mpr (Bool.eq_false_iff.mpr (fun h' =>
          Bool.noConfusion (he.symm.trans (hf.2 _ _ (hu x y hx hy) (hr.close _ _ hx hy) h'))))
      rw [rs_cons,rs_flat,he,ind_false,D.rank_one ha (fun x hx => hv _ x ha hx)]
      have hw : ∀ A ∈ q.kids, rs (f A) (fun r => (r.k-1)*ind (F r.p)) = 0 := by
        intro A hA
        refine rs_eq_zero ?_
        intro r hr'
        have hq := (hs A hA).member _ hr'
        have hp := prices_below (hs _ hA) hr' (fun x y hx hy =>
          hr.close _ _ (hl.below _ hA x hx) (hl.below _ hA y hy))
        have hg : F r.p = false := Bool.eq_false_iff.mpr (fun hw =>
          Bool.noConfusion (he.symm.trans (hf.2 _ _ (Rat.le_of_lt hq.2.2.pos) hp hw)))
        simp [hg]
      rw [rs_eq_zero hw]
      grind
    | true =>
      have hm : rs q.kids D.rank = D.rank q.top := by
        apply hl.rank_sum
        intro A hA C hC x y hx hy hxy
        apply Classical.byContradiction
        intro hn
        have hf' := (hd _ _ (hl.below _ hA x hx) (hl.below _ hC y hy)).mp hxy
        rw [hr.apart _ hA _ hC hn x y hx hy,he] at hf'
        contradiction
      rw [← hm,rs_cons,rs_flat,he,ind_true]
      rw [rs_congr (xs:=q.kids) (f:=D.rank)
        (g:=fun A => 1 + rs (f A) (fun r => (r.k-1)*ind (F r.p)))
        (fun A hA => ih A hA (fun x y hx hy => hu x y (hl.below _ hA _ hx) (hl.below _ hA _ hy))
          (fun x y hx hy => hd x y (hl.below _ hA _ hx) (hl.below _ hA _ hy))),
        rs_add,rs_const]
      unfold Branch.k
      grind
end Strata
end ConstrainedForest
