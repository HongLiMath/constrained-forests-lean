import RootRemoval
/-! In one growth interval each active component in the strip is charged to an incident comparison edge or to one of the two witnesses. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable {I : Instance} {S X : I.Cut} {F M : I.Edges} {x z u : I.Vertex}
    {B : I.Partition} {qs : I.History} {a : I.EventState}

def TwoCover (I : Instance) (S : I.Cut) (F : I.Edges) (x z : I.Vertex) :=
  ∀ X, sub X S → I.misses F X → X x=X z → I.f X=false

theorem missed_degree (hm : ¬I.misses F X) : 1≤I.degree F X := by
  obtain ⟨e,he⟩ := Classical.not_forall.mp hm
  have hf := Classical.byContradiction (fun h => he (fun h' => False.elim (h h')))
  have hh := rs_ge (f:=fun i => ind (F i)*ind (I.cutBit X i))
    (fun _ _ => Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _)) (mem_all e)
  have hx : I.cutBit X e=true := (I.cutBit_iff X e).mpr (fun h => he (fun _ => h))
  dsimp only at hh
  rwa [hf,hx,ind_true,Rat.one_mul] at hh

theorem TwoCover.single (h : I.TwoCover S F x z) (hs : sub X S) (hx : I.f X=true) :
    1≤I.degree F X+ind (X x)+ind (X z) := by
  have hn : 0≤I.degree F X := rs_nonneg (fun _ _ => Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _))
  by_cases hm : I.misses F X
  · have hh : X x≠X z := fun he => Bool.noConfusion ((h _ hs hm he).symm.trans hx)
    cases ha : X x <;> cases hb : X z <;> simp <;> grind
  exact (show ∀ a b c : Rat, 1≤a → 0≤b → 0≤c → 1≤a+b+c by intros;grind)
    _ _ _ (missed_degree hm) (ind_nonneg _) (ind_nonneg _)

theorem witness_sum (I : Instance) (B : I.Partition) (x : I.Vertex) :
    ind (I.activeAt B x)=rs (List.finRange I.n) (fun u => ind (I.act B u)*ind (B.fiber u x)) := by
  rw [rs_one (a:=B.rep x),I.act_rep,B.fiber_mem.mpr rfl,ind_true,Rat.mul_one]
  intro i hi
  rw [Bool.eq_false_iff.mpr (mt B.fiber_mem.mp (Ne.symm hi)),ind_false,Rat.mul_zero]

theorem TwoCover.interval (h : I.TwoCover S F x z) (hs : B.stable S) :
    I.localCount S B≤pairCost (I.integral F) (I.rate B)+ind (I.activeAt B x)+ind (I.activeAt B z) := by
  rw [I.rate_charge,I.witness_sum,I.witness_sum,←rs_add,←rs_add]
  apply rs_mono_fin
  intro v
  rw [I.capY_integral,cap,ind_and]
  have hn : 0≤I.degree F (B.fiber v) :=
    rs_nonneg (fun _ _ => Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _))
  cases hv : I.act B v with
  | false => simp;exact Rat.le_refl
  | true =>
    rw [ind_true,Rat.one_mul,Rat.one_mul,Rat.one_mul,Rat.mul_one]
    cases he : S v with
    | false => exact Rat.add_nonneg (Rat.add_nonneg hn (ind_nonneg _)) (ind_nonneg _)
    | true =>
      apply h.single _ hv
      intro i hi
      have hw := (B.stable_rep S).mp hs i
      rw [B.fiber_mem.mp hi] at hw
      exact hw.symm.trans he
end ConstrainedForest.Instance
