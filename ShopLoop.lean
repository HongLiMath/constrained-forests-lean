import BuyStar
/-! Running the finite star search to exhaustion. Every intermediate
tree, including the first and last one, is retained. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal BSet
theorem pre_step {p q k l j v r : Rat} (hp : p ≤ k*(l-j)) (hq : q < k*v) (he : j = r+v) :
    p+q ≤ k*(l-r) := by subst j; grind

namespace Instance.Space
variable {I : Instance} (S : I.Space)
structure Paid (q : I.Shopping) : Prop where
  valid : S.Sound q.C q.F
  built : S.Built q.C
  allowed : sub q.F S.M
  billed : I.cost q.F ≤ q.pre
  discount : q.pre ≤ (1-gammaCF)*(mst S.P S.original.d-mst S.P q.C.d)
  peak : root S.P q.C.d ≤ root S.P S.original.d

def beginShop : I.Shopping := ⟨S.original,nil,0⟩
def offer (q : I.Shopping) := S.trial q.C q.F
def shop : Nat → I.Shopping → I.Shopping × List I.Edges
  | 0,q => (q,[S.offer q])
  | k+1,q => match S.pickStar q.C with
    | none => (q,[S.offer q])
    | some t =>
        let result := shop k (t.buy q)
        (result.1,S.offer q :: result.2)

def purchased := S.shop (I.n*I.n) S.beginShop
def finalShop := S.purchased.1
def tests := S.purchased.2

theorem paid_initial (hs : S.Ok) : S.Paid S.beginShop := by
  constructor
  · exact S.init hs
  · exact .init
  · exact fun _ he => False.elim (Bool.noConfusion he)
  · change I.cost nil ≤ 0
    rw [← I.price_actual,I.zero_price]; exact Rat.le_refl
  · exact (show ∀ k p : Rat, 0 ≤ k*(p-p) by intros; grind) _ _
  · exact Rat.le_refl

theorem Paid.next {S : I.Space} {q : I.Shopping} (h : S.Paid q) {t : I.Star}
    (ht : S.pickStar q.C = some t) : S.Paid (t.buy q) ∧
      positivePairs (t.buy q).C.d < positivePairs q.C.d := by
  obtain ⟨hl,hp⟩ := S.pick_some ht
  obtain ⟨h1,h2,h3⟩ := h.valid.buy_spec hl
  refine ⟨⟨h3,?_,sub_cup h.allowed h1,?_,?_,?_⟩,h.valid.buy_progress hl hp⟩
  · exact (h.built.step hl.2.1 hl.2.2.1).step hl.2.1 hl.2.2.2
  · exact Rat.le_trans (I.cost_union _ _) (price_add h.billed h2)
  · exact pre_step h.discount hp (h.valid.star_drop hl)
  · exact Rat.le_trans (root_mono h.valid.term_nn (fun _ _ _ _ => t.no_increase q _ _)) h.peak

theorem shop_spec {q : I.Shopping} (hq : S.Paid q) {k : Nat} (hk : positivePairs q.C.d ≤ k) :
    let r := S.shop k q
    S.Paid r.1 ∧ S.Settled r.1.C ∧ S.offer q ∈ r.2 ∧ S.offer r.1 ∈ r.2 ∧ r.2.length ≤ k+1 := by
  induction k generalizing q with
  | zero =>
    refine ⟨hq,S.pick_none ?_,List.mem_cons_self,List.mem_cons_self,Nat.le_refl _⟩
    cases he : S.pickStar q.C with
    | none => exact he
    | some t =>
      have := (hq.next he).2
      omega
  | succ k ih =>
    simp only [shop]
    split
    next he => exact ⟨hq,S.pick_none he,List.mem_cons_self,List.mem_cons_self,by simp⟩
    next t he =>
      obtain ⟨hp,hd⟩ := hq.next he
      obtain ⟨h1,h2,_,h3,h4⟩ := ih hp (by omega)
      exact ⟨h1,h2,List.mem_cons_self,List.mem_cons_of_mem _ h3,Nat.succ_le_succ h4⟩

theorem final_spec (h : S.Ok) :
    S.Paid S.finalShop ∧ S.Settled S.finalShop.C ∧
    S.offer S.beginShop ∈ S.tests ∧ S.offer S.finalShop ∈ S.tests ∧
    S.tests.length ≤ I.n*I.n+1 := S.shop_spec (S.paid_initial h) (pairs_count _)

end Instance.Space
end ConstrainedForest
#print axioms ConstrainedForest.Instance.Space.final_spec
