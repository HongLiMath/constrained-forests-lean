import UsablePairs
/-! Grow a connected remainder while reserving a neighbor of w outside it. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V U W C R : List α} {G T : Graph α}
    {a b c d e w x y z : α} {k : Nat}

omit [DecidableEq α] in
theorem Joins.extend_one (h : Joins U G) (hx : x ∈ U) (he : Adj G x y) :
    Joins (y::U) G := by
  apply h.attach (fun _ hu => List.mem_cons_of_mem _ hu)
  intro a ha hn
  have hh := (List.mem_cons.mp ha).resolve_right hn
  subst a
  exact ⟨x,hx,he.symm⟩

omit [DecidableEq α] in
theorem fresh_from (hd : V.Nodup) (he : U.length < V.length) : ∃ x ∈ V, x ∉ U := by
  apply Classical.byContradiction
  intro hn
  have hh : InSet U V := fun x hx => Classical.byContradiction fun he' => hn ⟨x,hx,he'⟩
  exact Nat.not_le_of_lt he (length_included hd hh)

structure Remainder (V : List α) (G : Graph α) (w z y : α) (U : List α) : Prop where
  reserve : y ∈ V
  other : y ≠ w
  neighbor : Adj G w y
  inside : Subfamily V U
  joined : Joins U G
  avoids : w ∉ U
  out : y ∉ U
  contains : z ∈ U

namespace Remainder
variable (h : Remainder V G w z y U)
include h
theorem supported : InSet (exceptPair V w y) U := by
  intro b hb
  exact in_exceptPair.mpr ⟨h.inside.incl _ hb,
    fun he => h.avoids (he ▸ hb),fun he => h.out (he ▸ hb)⟩

omit [DecidableEq α] in
theorem grow (hx : x ∈ U) (ha : a ∈ V) (he : Adj G x a) (hn : a ∉ U)
    (haw : a ≠ w) (hb : b ∈ V) (hbw : b ≠ w) (hwb : Adj G w b) (ho : b ∉ U)
    (hne : b ≠ a) : Remainder V G w z b (a::U) := by
  refine ⟨hb,hbw,hwb,⟨List.nodup_cons.mpr ⟨hn,h.inside.unique⟩,?_⟩,
    h.joined.extend_one hx he,by simp [Ne.symm haw,h.avoids],by simp [hne,ho],
    List.mem_cons_of_mem _ h.contains⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl|ht
  · exact ha
  · exact h.inside.incl _ ht
end Remainder
end ConstrainedForest.FG
