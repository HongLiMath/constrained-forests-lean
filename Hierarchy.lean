import StrictBalls
/-! The initial hierarchy is obtained directly from the coarse
ultrametric. Zero-distance classes remain unsplit. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open Planar BSet Kruskal
variable {n : Nat} {P B A : Mask n} {u : Table n} {L : Book n}

/-- This test is automatic for strict subballs of an ultrametric. It also bounds
    the worklist on arbitrary tables. -/
def room (B : Mask n) := max 1 (card B)
def fitsPivot (B : Mask n) (q : Branch n) := decide ((q.kids.map room).sum ≤ room B)

theorem fits_legal {q : Branch n} (hq : q.Legal) : fitsPivot q.top q = true := by
  have hc : (((q.kids.map room).sum:Nat):Rat) = mass q.top := by
    rw [cast_sum_nat,← hq.sum_mass]
    apply rs_congr
    intro A ha
    obtain ⟨x,hx⟩ := hq.live A ha
    have hu := mass_positive hx
    rw [mass_card] at hu
    have hl : 1 ≤ card A := Rat.natCast_le_natCast.mp hu
    rw [room,Nat.max_eq_right hl,mass_card]
  rw [mass_card] at hc
  apply decide_eq_true
  have he : (q.kids.map room).sum = card q.top := by exact_mod_cast hc
  rw [he]; exact Nat.le_max_right _ _

def build (u : Table n) : Nat → Mask n → Book n
  | 0, _ => []
  | k+1, B =>
    let q := pivot B u
    if 0 < q.p then if fitsPivot B q then q :: q.kids.flatMap (build u k) else [] else []

def hierarchy (P : Mask n) (u : Table n) := build u n P

theorem build_spec (h : UltraOn P u) {k : Nat} (hs : sub B P) (hb : Live B)
    (hk : card B ≤ k) : Initial u B (build u k B) := by
  induction k generalizing B with
  | zero =>
    have h0 := Nat.eq_zero_of_le_zero hk
    obtain ⟨x,hx⟩ := hb
    have he := mass_positive hx
    rw [mass_card,h0] at he
    exact False.elim ((by decide : ¬ (1:Rat) ≤ 0) he)
  | succ k ih =>
    simp only [build]
    split
    next hp =>
      obtain ⟨hl,he⟩ := pivot_spec h hs hb hp
      rw [if_pos (show fitsPivot B (pivot B u)=true from fits_legal hl)]
      refine Layout.node hl he ?_
      intro A ha
      have hw : card A < card B := hl.smaller hl.many ha
      exact ih (sub_trans (hl.below _ ha) hs) (hl.live _ ha) (by omega)
    next hp => exact .leaf hb (span_zero h hs hb hp)

theorem hierarchy_spec (h : UltraOn P u) (hp : Live P) : Initial u P (hierarchy P u) :=
  build_spec h (sub_refl _) hp (card_le_n _)

theorem width (h : History u P L) {q : Branch n} (hq : q ∈ L) :
    q.p = span q.top u := by
  obtain ⟨_,hl,he⟩ := h.member _ hq
  obtain ⟨a,b,ha,hb,ht⟩ := he.attained hl
  obtain ⟨⟨x,y,hx,hy,hv⟩,hm⟩ := span_spec u hl.nonempty
  exact Rat.le_antisymm (ht ▸ hm _ _ ha hb) (hv ▸ he.close _ _ hx hy)

theorem prices_below (h : History u P L) {q : Branch n} (hq : q ∈ L)
    {p : Rat} (hw : ∀ x y, P x = true → P y = true → u x y ≤ p) : q.p ≤ p := by
  obtain ⟨hs,hl,he⟩ := h.member _ hq
  obtain ⟨a,b,ha,hb,ht⟩ := he.attained hl
  rw [← ht]
  exact hw a b (hs a ha) (hs b hb)

theorem history_length (h : History u B L) :
    rs L (fun q => q.k-1) ≤ mass B-1 := by
  refine h.descend (F:=fun A => mass A-1) ?_ ?_
  · rintro A _ ⟨x,hx⟩ _
    have := mass_positive hx
    grind
  · intro q hq
    have hl := (h.member _ hq).2.1
    rw [rs_sub,hl.sum_mass,rs_const,Rat.mul_one]
    unfold Branch.k
    grind
end ConstrainedForest.Strata
