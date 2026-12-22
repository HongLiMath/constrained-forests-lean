import LocalLinks
/-! Edge charging by the owning merger and exact excess identities. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open Planar BSet Kruskal Off
variable {n : Nat} {P B : Mask n} {u : Table n} {L : Book n} {q : Branch n}
    {G : Near.Graph n} {f : Rat → Rat}

theorem owner_sum (h : History u B L) (hf : f 0 = 0) (x y : Node n) :
    rs L (fun q => f q.p * ind (q.owns x y)) = f (pairFee u x y) * ind (both B x y) := by
  let F := fun A => f (pairFee u x y)*ind (both A x y)
  have hz : ∀ A, sub A B → Live A → ZeroOn u A → F A = 0 := by
    intro A _ _ ht
    unfold F
    cases he : both A x y with
    | false => simp
    | true =>
      obtain ⟨hx,hy⟩ := (Bool.and_eq_true _ _).mp he
      have hw : pairFee u x y = 0 := by
        cases x <;> cases y <;> first | contradiction | exact ht _ _ hx hy
      simp [hw,hf]
  refine Eq.trans ?_ (h.lift_sum F hz)
  apply rs_congr
  intro q hq
  obtain ⟨_,hl,hr⟩ := h.member _ hq
  have he : f q.p * ind (q.owns x y) = f (pairFee u x y)*ind (q.owns x y) := by
    cases hp : q.owns x y with
    | false => simp
    | true => rw [hr.price hl hp]
  unfold F
  rw [he,hl.both_sum,rs_smul]
  grind

def degree (G : Near.Graph n) (A : Mask n) :=
  evaluate G (fun x y => ind (up A x != up A y))
def load (G : Near.Graph n) (q : Branch n) :=
  evaluate G (fun x y => ind (q.owns x y))
def excess (G : Near.Graph n) (A : Mask n) := degree G A - 2
def income (G : Near.Graph n) (q : Branch n) := rs q.kids (excess G)
def cost (G : Near.Graph n) (q : Branch n) := q.p*(income G q+excess G q.top)
def quote (G : Near.Graph n) (u : Table n) (f : Rat → Rat) :=
  evaluate G (fun x y => f (pairFee u x y))

theorem excess_nn (hg : Near.Suitable P G) (hs : sub B P) (hb : Live B) : 0 ≤ excess G B := by
  rw [excess,degree,eval_cut]
  have := hg.lower _ hs hb
  grind

theorem income_nn (hg : Near.Suitable P G) (hs : sub q.top P) (hl : q.Legal) : 0 ≤ income G q :=
  rs_nonneg (fun _ ha => excess_nn hg (sub_trans (hl.below _ ha) hs) (hl.live _ ha))

theorem load_eq (G : Near.Graph n) (h : q.Legal) :
    2*load G q = 2*(q.k-1) + (income G q - excess G q.top) := by
  have he : rs q.kids (degree G) = degree G q.top + 2*load G q := by
    unfold degree load
    rw [← eval_sum G q.kids (fun a b A => ind (up A a != up A b)),← eval_mul,← eval_add]
    exact rs_congr fun e _ => congrArg (e.len*·) (h.cut e.x e.y)
  unfold income excess Branch.k
  rw [rs_sub,rs_const,he]
  grind

theorem quote_eq (h : History u P L) (hg : Near.Suitable P G)
    (hd : ∀ x, u x x = 0) (hf : f 0 = 0) :
    rs L (fun q => f q.p * load G q) = quote G u f := by
  simp only [load,← eval_mul]
  rw [← eval_sum G L (fun x y q => f q.p*ind (q.owns x y))]
  apply rs_congr
  intro e he
  dsimp only
  rw [owner_sum h hf]
  have hn : e.x ≠ e.y → marked P e.x = true ∧ marked P e.y = true := hg.ends _ he
  congr 1
  revert hn
  cases e.x <;> cases e.y <;> simp [pairFee,hf,both,up,marked]
  next a b =>
    intro hn
    by_cases heq : a=b
    · simp [heq,hd,hf]
    · obtain ⟨ha,hb⟩ := hn heq
      simp [ha,hb]

theorem account (h : History u P L) (hg : Near.Suitable P G)
    (hd : ∀ x, u x x = 0) (hf : f 0 = 0) :
    rs L (fun q => f q.p*(income G q-excess G q.top)) =
      2*(quote G u f - rs L (fun q => q.tax f)) := by
  rw [← quote_eq h hg hd hf,← rs_sub,← rs_smul]
  apply rs_congr
  intro q hq
  have := load_eq G (h.member _ hq).2.1
  unfold Branch.tax
  grind
end ConstrainedForest.Strata
