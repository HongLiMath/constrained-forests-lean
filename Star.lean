import CollapsePrice
/-! The star search uses an explicit finite list of physical centers
and ordered terminal triples. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal BSet
def gamExp : Nat := 100*L₂
def gammaCF := halfPow gamExp
theorem gamma_pos : 0 < gammaCF := hp_pos _
theorem gamma_small : 11000*gammaCF ≤ 1 :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (hp_anti (show 14 ≤ gamExp by decide +kernel)) (by decide +kernel : (0:Rat) ≤ 11000))
      (by decide +kernel : 11000*halfPow 14 ≤ 1)
theorem lambda_scale_gamma : lambdaCF = gammaCF^100 := by
  unfold gammaCF lambdaCF
  rw [← hp_mul,show gamExp*100 = lamExp by decide +kernel]
theorem discount_pos : 0 < 1-gammaCF :=
  (show ∀ g : Rat, 11000*g ≤ 1 → 0 < 1-g by intros; grind) _ gamma_small

namespace Instance
structure Star (I : Instance) where
  x : I.Vertex
  a : I.Vertex
  b : I.Vertex
  c : I.Vertex

structure Shopping (I : Instance) where
  C : I.Chart
  F : I.Edges
  pre : Rat

variable {I : Instance}
namespace Star
variable (t : I.Star)
def legal (S : I.Space) := S.V t.x = true ∧ S.P t.a = true ∧ S.P t.b = true ∧ S.P t.c = true
def starPrice (C : I.Chart) := C.d t.x t.a + C.d t.x t.b + C.d t.x t.c
def value (u : Table I.n) := u t.a t.b + least (u t.a t.c) (u t.b t.c)
def saves (C : I.Chart) (u : Table I.n) := decide (t.starPrice C < (1-gammaCF)*t.value u)
def bought (C : I.Chart) := cup (cup (C.road t.x t.a) (C.road t.x t.b)) (C.road t.x t.c)
def buy (q : I.Shopping) : I.Shopping :=
  ⟨(q.C.identify t.a t.b).identify t.a t.c,cup q.F (t.bought q.C),q.pre + t.starPrice q.C⟩
end Star

namespace Space
variable (S : I.Space)
def stars :=
  let xs := (List.finRange I.n).filter S.V
  let ts := (List.finRange I.n).filter S.P
  xs.flatMap fun x => ts.flatMap fun a => ts.flatMap fun b =>
    ts.map fun c => (⟨x,a,b,c⟩ : I.Star)

theorem stars_mem {t : I.Star} : t ∈ S.stars ↔ t.legal S := by
  obtain ⟨x,a,b,c⟩ := t
  simp [stars,Star.legal,mem_all]
  exact ⟨fun ⟨_,hx,_,ha,_,hb,_,hc,rfl,rfl,rfl,rfl⟩ => ⟨hx,ha,hb,hc⟩,
    fun ⟨hx,ha,hb,hc⟩ => ⟨x,hx,a,ha,b,hb,c,hc,rfl,rfl,rfl,rfl⟩⟩

def pickStar (C : I.Chart) :=
  let u := bott S.P C.d
  S.stars.find? fun t => t.saves C u
def Settled (C : I.Chart) : Prop :=
  ∀ t : I.Star, t.legal S → (1-gammaCF)*t.value (bott S.P C.d) ≤ t.starPrice C

theorem pick_none {C : I.Chart} (h : S.pickStar C = none) : S.Settled C := by
  intro t ht
  have he := List.find?_eq_none.mp h t (S.stars_mem.mpr ht)
  exact Rat.not_lt.mp (fun hn => he (decide_eq_true hn))

theorem pick_some {C : I.Chart} {t : I.Star} (h : S.pickStar C = some t) :
    t.legal S ∧ t.starPrice C < (1-gammaCF)*t.value (bott S.P C.d) :=
  ⟨S.stars_mem.mp (List.mem_of_find?_eq_some h), by have ht := List.find?_some h; exact of_decide_eq_true ht⟩

theorem Sound.ready {S : I.Space} {C : I.Chart} {F : I.Edges} (h : S.Sound C F) :
    Ready S.P C.d := ⟨h.term_nn,fun i hi => h.diag _ (h.included i hi)⟩
end Space
end Instance
end ConstrainedForest
