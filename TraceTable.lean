import CoverLP
/-! The covering inequality and the simultaneous cost bound.
The graph used for the dual estimate may change prices but preserves cuts. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet Planar Kruskal
structure Solvers (α : Type) (n : Nat) where
  cut : CutSolver α
  lp : PairLP n

variable {α : Type} {n : Nat}
namespace Solvers
structure Sound (M : Solvers α n) : Prop where
  cut : MinSource M.cut
  lp : StrongDuality M.lp
  planar : ∃ π, Arrangement π ∧ OneSum π ∧ KPR π

variable (M : Solvers α n) (P : Mask n) (d : Table n) (site : Fin n → α)
    (G : List (Leg α)) (xs : List (Mask n))
def table := Trace.links P (Trace.solve P d site G M.cut M.lp xs)

structure Certificate (G' : List (Leg α)) : Prop where
  supported : legal P (M.table P d site G xs)
  cover : ∀ X ∈ xs, Trace.value P site G M.cut X ≤ boundary (M.table P d site G xs) X
  cost : bill d (M.table P d site G xs) ≤ 1000000*span G'

variable {M P d site G xs} {Q : Mask n} {G' : List (Leg α)}
    (h : M.Sound) (hi : ∀ a b, site a = site b → a=b) (hn : ∃ a, P a = true)
    (ht : Tree Q xs) (hs : sub P Q)
include h hi hn ht hs
theorem Sound.estimate (hd : ∀ a b, P a = true → P b = true → 0 ≤ d a b)
    (he : ∀ Y, Trace.hits G' Y = Trace.hits G Y)
    (hu : ∀ w, (∀ X ∈ xs, 0 ≤ w X) →
      (∀ a b, P a = true → P b = true → splitDist xs w a b ≤ d a b) →
      ∃ v : Table n, Dominates P v site G' ∧ (∀ a, P a = true → v a a = 0) ∧
        ∀ a b, P a = true → P b = true → splitDist xs w a b ≤ v a b) :
    M.Certificate P d site G xs G' := by
  obtain ⟨hl,hq,w,hw,hb,hwz⟩ := Trace.solved h.cut h.lp hn hd site G xs
  obtain ⟨π,ha,hg,hk⟩ := h.planar
  obtain ⟨v,hv,h0,hm⟩ := hu w hw hb
  obtain ⟨F,_,hf,hc⟩ := hv.low_cost hn hi h0 hm (split_pseudo hw P)
    ((ht.padded ha hg hk hw).restrict hs)
  refine ⟨hl,hq,?_⟩
  rw [table,hwz]
  refine Rat.le_trans ?_ hc
  have hh : rs xs (fun X => w X * Trace.value P site G M.cut X) ≤
      rs G (fun e => splitDist xs w (F e.x) (F e.y)) := pullback h.cut hw hf
  have hid : rs G' (fun e => splitDist xs w (F e.x) (F e.y)) =
      rs G (fun e => splitDist xs w (F e.x) (F e.y)) := by
    unfold splitDist
    rw [rs_swap,rs_swap G]
    apply rs_congr
    intro X _
    rw [rs_smul,rs_smul,show rs G' (fun e => ind (X (F e.x) != X (F e.y))) = _
      from he (fun x => X (F x))]
    rfl
  rw [hid]
  exact hh

theorem Sound.unrestricted (hd : Pseudo P d) (hg : Dominates P d site G) :
    M.Certificate P d site G xs G :=
  h.estimate hi hn ht hs hd.nn (fun _ => rfl) (fun _ _ hb => ⟨d,hg,hd.diag,hb⟩)

theorem Sound.restricted (hd : Pseudo P d) {p : Rat}
    (hr : ∀ X ∈ xs, ∀ a b, P a = true → P b = true → d a b ≤ 10*p → X a = X b)
    (he : ∀ Y, Trace.hits G' Y = Trace.hits G Y)
    (hg : ∀ u, ShortQuotient P d u p → Dominates P u site G') :
    M.Certificate P d site G xs G' := by
  apply h.estimate hi hn ht hs hd.nn he
  intro w hw hb
  have hp := split_pseudo hw P
  have hu : ShortQuotient P d (splitDist xs w) p :=
    ⟨hp,hb,fun a b ha hb hl => Planar.split_zero (fun X hx => hr X hx a b ha hb hl)⟩
  exact ⟨_,hg _ hu,hp.diag,fun _ _ _ _ => Rat.le_refl⟩
end Solvers
end ConstrainedForest
#print axioms ConstrainedForest.Solvers.Sound.restricted
