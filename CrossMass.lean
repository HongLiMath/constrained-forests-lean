import Ultra
/-! A split trail is charged exactly at the merge of its two ends. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet Off Kruskal
namespace Kruskal
variable {n m : Nat}
def Merge.delta (q : Merge n) (x y : Fin n) :=
  ind (q.next.cell x y) - ind (q.B.cell x y)
def Merge.increase (q : Merge n) (p : Wire n m) : Rat :=
  match p.src,p.dst with
  | some x,some y => q.delta x y
  | _,_ => 0

def splitInd (a b : Bool) (x y : Bool) : Rat :=
  ind (a != x) + ind (b != y) - ind ((a || b) != (x || y))

theorem delta_ind {q : Merge n} (hd : q.B.cell q.a q.b = false) (x y : Fin n) :
    2*q.delta x y = splitInd (q.B.cell q.a x) (q.B.cell q.b x)
      (q.B.cell q.a y) (q.B.cell q.b y) := by
  have hx := q.B.distinct hd x
  have hy := q.B.distinct hd y
  have hu := q.B.stable_cell q.a x y
  have hv := q.B.stable_cell q.b x y
  have hm : q.B.cell q.a x = true → q.B.cell q.a y = true → q.B.cell x y = true :=
    fun e f => q.B.trans (q.B.symm e) f
  have hn : q.B.cell q.b x = true → q.B.cell q.b y = true → q.B.cell x y = true :=
    fun e f => q.B.trans (q.B.symm e) f
  unfold Merge.delta Merge.next
  simp only [Blocks.join,Blocks.touch,cup,splitInd]
  cases h1 : q.B.cell q.a x <;> cases h2 : q.B.cell q.b x <;>
    cases h3 : q.B.cell q.a y <;> cases h4 : q.B.cell q.b y <;>
    cases h5 : q.B.cell x y <;> first | decide +kernel | grind

theorem increase_eq {q : Merge n} (hd : q.B.cell q.a q.b = false) (p : Wire n m) :
    2*q.increase p = Wire.hit (up (q.B.cell q.a)) p + Wire.hit (up (q.B.cell q.b)) p -
      Wire.hit (up (q.B.touch q.a q.b)) p := by
  obtain ⟨x,y,z⟩ := p
  cases x <;> cases y
  · change (2:Rat)*0 = 0+0-0
    decide +kernel
  · rename_i y
    have he := q.B.distinct hd y
    simp only [Merge.increase,Wire.hit,up,Blocks.touch,cup]
    cases ha : q.B.cell q.a y <;> cases hb : q.B.cell q.b y <;> first | decide +kernel | grind
  · rename_i x
    have he := q.B.distinct hd x
    simp only [Merge.increase,Wire.hit,up,Blocks.touch,cup]
    cases ha : q.B.cell q.a x <;> cases hb : q.B.cell q.b x <;> first | decide +kernel | grind
  · exact delta_ind hd _ _
end Kruskal
namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem)
def newly (q : Merge I.n) := I.copySize * rs H.G q.increase
def totalDegree (B : Group I.n) := B.cellSum H.P H.degree
def excess (B : Group I.n) := H.totalDegree B - 2*B.rank H.P

theorem new_mass {q : Merge I.n} (hd : q.B.cell q.a q.b = false) :
    2*H.newly q = H.degree (q.B.cell q.a) + H.degree (q.B.cell q.b) -
      H.degree (q.B.touch q.a q.b) := by
  have he : 2*rs H.G q.increase = Off.size H.G (up (q.B.cell q.a)) +
      Off.size H.G (up (q.B.cell q.b)) - Off.size H.G (up (q.B.touch q.a q.b)) := by
    unfold Off.size
    rw [← rs_smul,← rs_add,← rs_sub]
    exact rs_congr (fun p _ => increase_eq hd p)
  have aux : ∀ a b c d x : Rat, 2*a = b+c-d → 2*(x*a) = x*b+x*c-x*d := by
    intro a b c d x h
    have hx := congrArg (fun z => x*z) h
    dsimp only at hx
    grind
  exact aux _ _ _ _ _ he

theorem excess_move {d : Table I.n} {q : Merge I.n} (hl : Least H.P d q) :
    H.excess q.B - H.excess q.next = 2*(H.newly q-1) := by
  have h1 := q.B.cellSum_join hl.left hl.right hl.fresh H.degree
  have h2 := q.B.rank_join hl.left hl.right hl.fresh
  have aux : ∀ x y a b c r s t : Rat, x+c = y+a+b → r = s+1 → 2*t = a+b-c →
      (x-2*r)-(y-2*s) = 2*(t-1) := by intros; grind
  exact aux _ _ _ _ _ _ _ _ h1 h2 (H.new_mass hl.fresh)
end Instance.TrailSystem
end ConstrainedForest
