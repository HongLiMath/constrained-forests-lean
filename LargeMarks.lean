import LargeSum
/-! The four exclusions from a cheap matching. The first child
serves as a permanent representative of the connected remainder. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Strata Off
variable {n : Nat} {q : Branch n} {A C : Planar.Mask n}
theorem Near.same_eq : Near.same A C ↔ A = C := by
  constructor
  · intro he
    funext i
    have ht := congrArg (fun ys : List Bool => ys[i.val]?) he
    simpa [i.isLt] using ht
  · rintro rfl; rfl
def Strata.Branch.firstKid (q : Branch n) := q.kids.headD q.top
theorem Strata.Branch.Legal.first_mem (hl : q.Legal) : q.firstKid ∈ q.kids := by
  have h := hl.many
  unfold firstKid
  cases he : q.kids with
  | nil => rw [he] at h; contradiction
  | cons => exact List.mem_cons_self

theorem Strata.Branch.Legal.first_count (hl : q.Legal) :
    rs q.kids (fun A => ind (decide (Near.same A q.firstKid))) = 1 := by
  rw [rs_single hl.unique hl.first_mem]
  · rw [decide_eq_true (Near.same_eq.mpr rfl)]; rfl
  · intro A _ hn
    rw [decide_eq_false (fun h => hn (Near.same_eq.mp h))]; rfl

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (A : I.Cut)
def atDear := (H.auxTree d M q).any fun i => !H.cheap d q i && i.across A
def depleted := decide (ν < Strata.excess (H.market d M) A) || decide (ν < H.childLoss d M q A)
def blocked := attached xs q A || H.atDear d M q A || decide (Near.same A q.firstKid) ||
  H.depleted d M q A
def blockCount := rs q.kids (fun C => ind (H.blocked d M xs q C))
def blockDegree := rs q.kids (fun C =>
  ind (H.blocked d M xs q C) * Strata.degree (H.market d M) C)
def depletion := rs q.kids (fun C => ind (H.depleted d M q C))

variable {H d M xs q A} {e : Link I}
theorem first_blocked (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) : H.blocked d M xs q q.firstKid = true := by
  simp [blocked,show Near.same q.firstKid q.firstKid from rfl]

theorem eligible_iff :
    H.blocked d M xs q A = false ↔
      attached xs q A = false ∧ H.atDear d M q A = false ∧ A ≠ q.firstKid ∧
      Strata.excess (H.market d M) A ≤ ν ∧ H.childLoss d M q A ≤ ν := by
  simp only [blocked,depleted,Bool.or_eq_false_iff,decide_eq_false_iff_not,
    Rat.not_lt,Near.same_eq,and_assoc,ne_eq]

theorem Priced.dear_hits (h : H.Priced d) (hq : q ∈ H.book d) (M : Engine I) :
    rs q.kids (fun C => ind (H.atDear d M q C)) ≤ 2*H.dearCount d M q := by
  have he : rs q.kids (fun C => ind (H.atDear d M q C)) ≤
      rs q.kids (fun C => rs (H.auxTree d M q) (fun i =>
        ind (!H.cheap d q i && i.across C))) := rs_mono (fun _ _ => any_count _ _)
  apply Rat.le_trans he
  rw [rs_swap q.kids (H.auxTree d M q) (fun C i => ind (!H.cheap d q i && i.across C)),
    dearCount,← rs_smul]
  apply rs_mono
  intro i hi
  have ht := (h.aug_local hq ((h.aux_tree hq M).2.1 _ hi)).1
  cases H.cheap d q i with
  | true => simp [Rat.le_refl]
  | false => simp [local_incidence (h.coarse.member _ hq).2.1 ht,Rat.le_refl]
end Instance.TrailSystem
end ConstrainedForest
