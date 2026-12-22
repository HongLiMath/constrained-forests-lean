import FiniteLaw
/-! General rational optimization and dual recovery, restricted to
zero-one columns. The statement is independent of any graph or of
the requirement function. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α : Type}
def InSet (xs ys : List α) := ∀ i ∈ ys, i ∈ xs
def Nonnegative (xs : List α) (c : α → Rat) := ∀ i ∈ xs, 0 ≤ c i

/-- The upper bounds are stated in the equivalent nonnegative
linear-functional form. Repeated labels in xs contribute additively. -/
def Capacity (xs : List α) (b : α → Rat) (m : Law (List α)) :=
  ∀ w, Nonnegative xs w → m.mean (fun t => rs t w) ≤ rs xs (fun i => b i*w i)

abbrev Decomposer (α : Type) :=
  List α → (α → Rat) → ((α → Rat) → List α) → Law (List α)

/-- Oracle form of rational LP separation and recovery for the dominant
of the convex hull of a finite zero-one family. A separating objective
must be nonnegative because of the added positive orthant. The support
bound is the ambient dimension plus one. See Groetschel, Lovasz and
Schrijver, Geometric Algorithms and Combinatorial Optimization, Ch. 6.
This is an external solver specification, not a tree packing assumption. -/
def ConvexRecovery (solve : Decomposer α) :=
  ∀ (xs : List α) (b : α → Rat) (select : (α → Rat) → List α)
    (family : List α → Prop), Nonnegative xs b →
    (∀ t, family t → t.Nodup ∧ InSet xs t) →
    (∀ w, Nonnegative xs w → family (select w) ∧ ∀ t, family t → rs (select w) w ≤ rs t w) →
    let m := solve xs b select
    (m.Valid ∧ m.Supports family ∧ m.length ≤ xs.length+1 ∧ Capacity xs b m) ∨
      ∃ w, Nonnegative xs w ∧ rs xs (fun i => b i*w i) < rs (select w) w

namespace Capacity
variable {xs : List α} {b c : α → Rat} {m : Law (List α)}
theorem mono (h : Capacity xs b m) (he : ∀ i ∈ xs, b i ≤ c i) : Capacity xs c m :=
  fun w hw => Rat.le_trans (h w hw)
    (rs_mono fun _ hi => Rat.mul_le_mul_of_nonneg_right (he _ hi) (hw _ hi))

theorem event_bound (h : Capacity xs b m) (p : α → Bool) :
    m.mean (fun t => rs t (fun i => ind (p i))) ≤ rs xs (fun i => b i*ind (p i)) :=
  h _ (fun _ _ => ind_nonneg _)
end Capacity

namespace Ends
open Strata Kruskal Planar
variable {n : Nat} (E : Ends n α) (P : Mask n) (B : Group n) (xs : List α)
    (r : α → Rat) (M : Decomposer α)

def candidate (t : List α) := t.Nodup ∧ InSet xs t ∧ E.tree P B t
def distribution := M xs r (fun w => E.greedy xs w B)

structure Packed (m : Law (List α)) : Prop where
  valid : m.Valid
  trees : m.Supports (E.candidate P B xs)
  loads : Capacity xs r m
  small : m.length ≤ xs.length+1

variable {E P B xs r M}
theorem decompose (hm : ConvexRecovery M) (hs : E.supported P xs) (hp : Live P)
    (hr : Nonnegative xs r) (hc : E.Cover P B xs r 0) :
    E.Packed P B xs r (E.distribution B xs r M) := by
  have hu := hc.connects (by decide +kernel)
  have hw : ∀ w, Nonnegative xs w →
      E.candidate P B xs (E.greedy xs w B) ∧
      ∀ t, E.candidate P B xs t → rs (E.greedy xs w B) w ≤ rs t w := by
    intro w hn
    have h := greedy_spec hs hu w
    exact ⟨⟨h.unique,fun i hi => (h.mem i hi).1,h.is_tree hs hp⟩,
      fun _ ht => h.optimal hs hp ht.2.1 ht.2.2.2.1 hn⟩
  rcases hm xs r _ _ hr (fun _ ht => ⟨ht.1,ht.2.1⟩) hw with ⟨h1,h2,h3,h4⟩ | ⟨w,hn,hf⟩
  · exact ⟨h1,h2,h4,h3⟩
  · have he := (greedy_spec hs hu w).bound hs hp (fun _ hi => hi) hr Rat.le_refl hc (.inl rfl)
      hn (U:=0) Rat.le_refl
    rw [Rat.mul_zero,Rat.add_zero] at he
    exact False.elim (Rat.not_lt.mpr he hf)
end Ends
end ConstrainedForest
