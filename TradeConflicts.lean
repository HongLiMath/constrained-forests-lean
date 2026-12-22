import TradeData
/-! Only isolated attempts execute. A credited deletion belongs to an executing attempt and is untouched by the others. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open BSet Planar Strata Kruskal Off FG Law
variable {I : Instance} {α : Type}

namespace Trades
variable {H : I.TrailSystem} {d : Table I.n} {M : Engine I} {L : Book I.n} {a : I.Cut → Bool}
    {j : Nat} {q r v w : Branch I.n} {S : Choice I} {s : I.Site} {W C F T : Rat}
    {A : Trades I α} {i k l : α} {m : Move I} {g : α → Option (Move I)}
    {e f : Edge I.Vertex} {X U V Y Z : I.Cut} {ρ : Rat}

variable [DecidableEq α]

theorem active_iff : i ∈ A.active g ↔ i ∈ A.slots ∧ (∃ x, g i=some x) ∧
    ∀ k ∈ A.slots, k≠i → ∀ x, g k=some x → A.clash i k=false := by
  simp only [active,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false]
  have h1 (i : α) : (g i).isSome=true ↔ ∃ x, g i=some x := by cases g i <;> simp
  rw [h1]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  by_cases he : k=i
  · simp [he]
  cases hx : g k <;> simp [he]

theorem active_in (hi : i ∈ A.active g) : i ∈ A.slots := (active_iff.mp hi).1
theorem active_move (hi : i ∈ A.active g) : g i=some (A.pick g i) := by
  obtain ⟨x,hx⟩ := (active_iff.mp hi).2.1
  simp [pick,hx]
theorem active_unique (hi : i ∈ A.active g) (hk : k ∈ A.active g)
    (hq : q ∈ A.used i) (hr : q ∈ A.used k) : i=k := by
  apply Classical.byContradiction
  intro he
  have hh := (active_iff.mp hi).2.2 k (active_in hk) (Ne.symm he) _ (active_move hk)
  exact Bool.noConfusion (hh.symm.trans (clash_iff.mpr ⟨q,hq,hr⟩))

theorem saved_by (hi : i ∈ A.slots) (hq : q ∈ A.contest.saved g i) :
    i ∈ A.active g ∧ q ∈ A.wanted i := by
  obtain ⟨hm,hs,he⟩ := Law.Offers.won (A:=A.contest) hi hq
  exact ⟨active_iff.mpr ⟨hi,hs,fun k hk hn x hx => (clear_iff.mp (he k hk hn x hx)).1⟩,hm⟩

theorem saved_safe (hi : i ∈ A.slots) (hq : q ∈ A.contest.saved g i)
    (hk : k ∈ A.active g) (hn : k≠i) :
    q ∉ A.used k ∧ Stable (A.exposed k (A.pick g k)) (A.sideAt i q) :=
  (clear_iff.mp ((Law.Offers.won (A:=A.contest) hi hq).2.2
    _ (active_in hk) hn _ (active_move hk))).2

theorem chosen_ok (hd : Law.Draw A.slots (fun k => Law.thin ρ (A.law k)) g) (hi : i ∈ A.active g) :
    (A.law i).Occurs (A.pick g i) :=
  thin_occurs (by rw [←active_move hi];exact hd i (active_in hi))

end Trades
end ConstrainedForest.Instance.TrailSystem
