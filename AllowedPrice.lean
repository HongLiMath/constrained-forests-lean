import LargeBudget
/-! A local selection uses a subset of the auxiliary tree plus
cheap links. The new edges have uniformly bounded total price. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Kruskal
theorem price_selected {α : Type} {ys xs : List α} {w : α → Rat} {p k : Rat}
    (hw : Nonnegative xs w) (hp : 0 ≤ p) (hd : ys.Nodup)
    (hs : ∀ e ∈ ys, e ∈ xs ∨ w e ≤ p) (hk : (ys.length:Rat) ≤ k) :
    rs ys w ≤ rs xs w + k*p := by
  let free := fun i => decide (w i ≤ p)
  have hu : InSet xs (ys.filter fun i => !free i) := by
    intro i hi
    obtain ⟨hm,hw'⟩ := List.mem_filter.mp hi
    rcases hs i hm with hi | hi
    · exact hi
    · simp [free,hi] at hw'
  have he := rs_included (List.Nodup.sublist (List.filter_sublist) hd) hu hw
  have hh : rs (ys.filter free) w ≤ rs (ys.filter free) (fun _ => p) :=
    rs_mono (fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2)
  rw [rs_const] at hh
  have hf : ((ys.filter free).length:Rat) ≤ k :=
    Rat.le_trans (Rat.natCast_le_natCast.mpr (List.length_filter_le _ _)) hk
  have ht := Rat.le_trans hh (Rat.mul_le_mul_of_nonneg_right hf hp)
  rw [rs_parts ys free w,Rat.add_comm (rs xs w)]
  exact price_add ht he

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n) (e : Link I)
def cheap := decide (H.auxFee d q e ≤ ν*q.p)
def cheapLocal := (H.localList d M q).filter (H.cheap d q)
def allowed := H.auxTree d M q ++ (if H.large d q then H.cheapLocal d M q else [])
abbrev Choice (I : Instance) := Branch I.n → List (Link I)
def selectionPrice (S : Choice I) := rs (H.book d) fun r => rs (S r) (H.auxFee d r)
structure Acceptable (S : Choice I) : Prop where
  distinct : ∀ r ∈ H.book d, (S r).Nodup
  uses : ∀ r ∈ H.book d, InSet (H.allowed d M r) (S r)
  size : ∀ r ∈ H.book d, ((S r).length:Rat)+1 ≤ r.k

variable {H d M q e} {S : Choice I}
theorem from_allowed (he : e ∈ H.allowed d M q) :
    e ∈ H.auxTree d M q ∨ H.large d q = true ∧ e ∈ H.localList d M q ∧ H.cheap d q e = true := by
  simp only [allowed,List.mem_append] at he
  rcases he with he|he
  · exact .inl he
  · split at he
    next h => exact .inr ⟨h,List.mem_filter.mp he⟩
    next => contradiction

theorem Priced.allowed_sub (h : H.Priced d) (hq : q ∈ H.book d) :
    InSet (H.augLinks d M q) (H.allowed d M q) := by
  intro e he
  rcases from_allowed he with he | he
  · exact (h.aux_tree hq M).2.1 _ he
  · exact List.mem_append.mpr (.inl he.2.1)

theorem Acceptable.price (hs : H.Acceptable d M S) (h : H.Priced d) :
    H.selectionPrice d S ≤ H.treeTotal d M + ν*rs (H.book d) Branch.weight := by
  rw [selectionPrice,treeTotal,← rs_smul,← rs_add]
  apply rs_mono
  intro q hq
  have hp := Rat.mul_nonneg (Rat.le_of_lt nu_pos) (Rat.le_of_lt (h.coarse.member q hq).2.2.pos)
  have he : ∀ e ∈ S q, e ∈ H.auxTree d M q ∨ H.auxFee d q e ≤ ν*q.p := by
    intro e hi
    rcases from_allowed (hs.uses q hq e hi) with hh | hh
    · exact .inl hh
    · exact .inr (of_decide_eq_true hh.2.2)
  have hk := (show ∀ a b : Rat, a+1 ≤ b → a ≤ b by intros; grind) _ _ (hs.size q hq)
  rw [Branch.weight,← Rat.mul_assoc,Rat.mul_comm ν q.k,Rat.mul_assoc]
  exact price_selected (fun i _ => h.aux_nn hq i) hp (hs.distinct q hq) he hk
end Instance.TrailSystem
end ConstrainedForest
