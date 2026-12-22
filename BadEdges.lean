import MarkedKids
/-! The incompatible links at one merger. Use the actual predicate
on the two child sets, independently of any core coloring. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Off BSet Paint Kruskal Strata
variable (I : Instance) (q : Branch I.n)
def badEdge (x y : Node I.n) := q.kids.any fun A => q.kids.any fun C =>
  up A x && !(up A y) && up C y && I.f A && I.f C && I.f (cup A C)

variable {I q} {x y : Node I.n} {A C : I.Cut}
theorem bad_iff (hl : q.Legal) : badEdge I q x y = true ↔
    ∃ A ∈ q.kids, ∃ C ∈ q.kids, A ≠ C ∧ up A x = true ∧ up C y = true ∧
    I.f A = true ∧ I.f C = true ∧ I.f (cup A C) = true := by
  simp only [badEdge,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨A,ha,C,hc,⟨⟨⟨⟨hx,hd⟩,hy⟩,h0⟩,h1⟩,h2⟩
    exact ⟨A,ha,C,hc,by rintro rfl; exact Bool.noConfusion (hd.symm.trans hy),hx,hy,h0,h1,h2⟩
  · rintro ⟨A,ha,C,hc,hd,hx,hy,h0,h1,h2⟩
    have he : up A y = false := Bool.eq_false_iff.mpr (fun hh => hd (hl.one ha hc hh hy))
    exact ⟨A,ha,C,hc,⟨⟨⟨⟨hx,he⟩,hy⟩,h0⟩,h1⟩,h2⟩

theorem bad_owned (hl : q.Legal) (hb : badEdge I q x y = true) : q.owns x y = true := by
  obtain ⟨_,ha,_,hc,hd,hx,hy,_⟩ := (bad_iff hl).mp hb
  cases x <;> cases y <;> first | contradiction | exact hl.owns_of ha hc hd hx hy

variable (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (q : Branch I.n)
def trouble := evaluate (H.market d M) (fun x y => ind (badEdge I q x y))
def hitsBig (x y : Node I.n) := rs q.kids (fun A =>
  ind (H.heavy d M A) * ind (up A x != up A y))
def lightConflict (x y : Node I.n) :=
  let X := H.kidColors d M q
  conflict I X (tone (I:=I) X x) (tone (I:=I) X y)

theorem eval_big :
    evaluate (H.market d M) (H.hitsBig d M q) = H.largeLoad d M q := by
  unfold hitsBig largeLoad
  rw [eval_sum _ _ (fun x y A => ind (H.heavy d M A) * ind (up A x != up A y))]
  simp only [eval_mul,market_cut]

variable {H d M q}
theorem light_hit (hl : q.Legal) (ha : A ∈ H.selected d M q) (hc : C ∈ H.selected d M q)
    (hd : A ≠ C) (hx : up A x = true) (hy : up C y = true) (hf : I.f (cup A C) = true) :
    H.lightConflict d M q x y = true := by
  obtain ⟨i,hi⟩ := List.get_of_mem ha
  obtain ⟨j,hj⟩ := List.get_of_mem hc
  change H.kidColors d M q i = A at hi
  change H.kidColors d M q j = C at hj
  subst A C
  refine (conflict_iff I _).mpr ⟨i,j,by rintro rfl; contradiction,?_,?_,hf⟩
  · cases x with
    | none => contradiction
    | some => exact (hue_iff (kid_apart hl)).mpr hx
  · cases y with
    | none => contradiction
    | some => exact (hue_iff (kid_apart hl)).mpr hy

theorem hits_nn (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (q : Branch I.n)
    (x y : Node I.n) : 0 ≤ H.hitsBig d M q x y :=
  rs_nonneg fun _ _ => Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _)

theorem big_hit (ha : A ∈ q.kids) (he : 11/5 < H.bar d M A) (hn : up A x ≠ up A y) :
    1 ≤ H.hitsBig d M q x y := by
  have hw := rs_ge (xs:=q.kids)
    (f:=fun A => ind (H.heavy d M A) * ind (up A x != up A y))
    (fun _ _ => Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _)) ha
  simpa only [heavy,decide_eq_true he,bne_iff_ne.mpr hn,ind_true,Rat.one_mul] using hw

theorem count_bad (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (hl : q.Legal)
    (x y : Node I.n) : ind (badEdge I q x y) ≤
    ind (H.lightConflict d M q x y) + H.hitsBig d M q x y := by
  have hh := H.hits_nn d M q x y
  have hn := ind_nonneg (H.lightConflict d M q x y)
  cases he : badEdge I q x y with
  | false => exact Rat.add_nonneg hn hh
  | true =>
    obtain ⟨A,ha,C,hc,hd,hx,hy,h0,h1,h2⟩ := (bad_iff hl).mp he
    have hw : 1 ≤ H.hitsBig d M q x y → 1 ≤ ind (H.lightConflict d M q x y)+H.hitsBig d M q x y :=
      fun h => by rw [← Rat.zero_add (1:Rat)]; exact price_add hn h
    by_cases hA : H.bar d M A ≤ 11/5
    · by_cases hC : H.bar d M C ≤ 11/5
      · have ht := light_hit hl (selected_iff.mpr ⟨ha,h0,hA⟩) (selected_iff.mpr ⟨hc,h1,hC⟩)
          hd hx hy h2
        rw [ht,ind_true]
        exact Rat.le_trans (by rw [Rat.add_zero]; exact Rat.le_refl)
          (price_add Rat.le_refl hh)
      · exact hw (big_hit hc (Rat.not_le.mp hC)
          (fun ht => hd (hl.one ha hc hx (ht.trans hy))))
    · exact hw (big_hit ha (Rat.not_le.mp hA)
        (fun ht => hd (hl.one ha hc (ht.symm.trans hx) hy)))

theorem Arena.bad_links {s : I.Site} {L : Book I.n} (h : H.Arena d M s)
    (hc : H.Coarse d L) (hq : q ∈ L) (hf : H.bufferAt d q.p = false)
    (ht : I.Tested s.y (H.kidRows d M q)) :
    H.trouble d M q ≤ 63*income (H.market d M) q + 5*H.overhead s := by
  have he : H.trouble d M q ≤ H.incompatible d M (H.kidColors d M q) + H.largeLoad d M q := by
    rw [← eval_big,TrailSystem.incompatible,onColors,← eval_add]
    apply rs_mono
    intro e hm
    exact Rat.mul_le_mul_of_nonneg_left (H.count_bad d M (hc.member _ hq).2.1 _ _)
      ((h.placed.market_ok h.ready).nn e hm)
  exact (show ∀ a b c z r : Rat, a ≤ b+c → b ≤ 52*z + 5*r → c ≤ 11*z → a ≤ 63*z+5*r by
    intros; grind) _ _ _ _ _ he (h.marked_conflict hc hq hf ht) (h.heavy_degree hc hq)
end ConstrainedForest.Instance.TrailSystem
