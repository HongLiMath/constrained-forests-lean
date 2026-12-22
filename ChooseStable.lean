import StableScales
/-! Choose the first index certified for the participant and any active parent in the input book. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open Planar BSet FG Strata
variable {n : Nat} {P A B D : Mask n} {V S U W : List (Mask n)} {G : FG.Graph (Mask n)}
    {L R : Book n} {p e t : Rat} {w : Mask n → Mask n → Rat} {h : Mask n → Rat}
    {tip ok : Mask n → Prop} {rule : Branch n → Prop} {q : Branch n} {k : Nat}

variable {z b : Rat} {K : Nat}

variable {a : Nat → Rat} {j : Nat} {r : Branch n}

def inSync (L : Book n) (b : Mask n → Bool) (h : Mask n → Rat) (q : Branch n) (j : Nat) :=
  levelStable h heightAt q j &&
    L.all fun r => !(b r.top && decide (q.top ∈ r.kids)) || levelStable h heightAt r j

def chosenLevel (L : Book n) (b : Mask n → Bool) (h : Mask n → Rat) (q : Branch n) :=
  ((List.range 48).find? (inSync L b h q)).getD 0

variable {b' : Mask n → Bool}
theorem inSync_iff : inSync L b' h q j=true ↔
    levelStable h heightAt q j=true ∧
      ∀ r ∈ L, b' r.top=true → q.top ∈ r.kids → levelStable h heightAt r j=true := by
  simp only [inSync,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨hq,hr⟩
    refine ⟨hq,fun r hm ha hk => (hr _ hm).resolve_left ?_⟩
    simp [ha,hk]
  · rintro ⟨hq,hr⟩
    refine ⟨hq,?_⟩
    intro r hm
    cases ha : b' r.top with
    | false => exact Or.inl (by simp)
    | true =>
      by_cases hk : q.top ∈ r.kids
      · exact Or.inr (hr _ hm ha hk)
      · exact Or.inl (by simp [hk])

theorem choose_sync (hl : Layout tip rule P L) (hq : q ∈ L) (hn : q.top ≠ P)
    (ha : b' q.top=true)
    (hr : ∀ r ∈ L, b' r.top=true → Ladder h heightAt 24 r) :
    chosenLevel L b' h q < 48 ∧ inSync L b' h q (chosenLevel L b' h q)=true := by
  obtain ⟨r,hm,hx⟩ := hl.has_parent hq hn
  have hu := hr q hq ha
  have he : ∃ i ∈ List.range 48, inSync L b' h q i=true := by
    cases ht : b' r.top with
    | true =>
      obtain ⟨i,hi,h1,h2⟩ := hu.common (hr _ hm ht)
      refine ⟨i,List.mem_range.mpr hi,inSync_iff.mpr ⟨h1,?_⟩⟩
      intro u hv _ hw
      rwa [hl.parent_unique hv hm hw hx]
    | false =>
      obtain ⟨i,hi,h1,_⟩ := hu.common hu
      refine ⟨i,List.mem_range.mpr hi,inSync_iff.mpr ⟨h1,?_⟩⟩
      intro u hv hv' hw
      rw [hl.parent_unique hv hm hw hx,ht] at hv'
      contradiction
  unfold chosenLevel
  cases hv : (List.range 48).find? (inSync L b' h q) with
  | none =>
    obtain ⟨i,hi,h1⟩ := he
    exact False.elim (List.find?_eq_none.mp hv _ hi h1)
  | some i =>
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hv),List.find?_some hv⟩
end ConstrainedForest.Cuts
