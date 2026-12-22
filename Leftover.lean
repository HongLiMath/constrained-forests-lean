import Expansion
/-! A family of disjoint nonempty pieces and the complement inside a
fixed list. The ordering of the complement is that of the input list. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α : Type} (V : List α) (Z : List (List α))
structure Pieces : Prop where
  unique : Z.Nodup
  nonempty : ∀ A ∈ Z, ∃ a, a ∈ A
  within : ∀ A ∈ Z, Subfamily V A
  separate : ∀ A ∈ Z, ∀ B ∈ Z, ∀ a ∈ A, a ∈ B → A = B

def leftover [DecidableEq α] := V.filter (fun a => decide (a ∉ Z.flatten))

variable {V Z} {W : List (List α)} {a : α}
theorem Grouping.pieces (h : Grouping V Z) : Pieces V Z :=
  ⟨h.unique,h.nonempty,h.within,h.separate⟩
theorem Pieces.limit (h : Pieces V Z) (hw : Subfamily Z W) : Pieces V W :=
  ⟨hw.unique,fun A ha => h.nonempty _ (hw.incl A ha),fun A ha => h.within _ (hw.incl A ha),
    fun A ha B hb => h.separate _ (hw.incl A ha) _ (hw.incl B hb)⟩

theorem Pieces.shrink (h : Pieces V Z) (f : List α → List α)
    (hs : ∀ A ∈ Z, Subfamily A (f A)) (hn : ∀ A ∈ Z, ∃ a, a ∈ f A) :
    Pieces V (Z.map f) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ h.unique
    intro A B ha hb hne he
    obtain ⟨v,hv⟩ := hn _ ha
    exact hne (h.separate _ ha _ hb v ((hs _ ha).incl v hv)
      ((hs _ hb).incl v (he ▸ hv)))
  · intro A hA
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hA
    exact hn _ ha
  · intro A hA
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hA
    exact (h.within _ ha).trans (hs _ ha)
  · intro A hA B hB v hv hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hA
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hB
    exact congrArg f (h.separate _ ha _ hb v ((hs _ ha).incl _ hv) ((hs _ hb).incl _ hw))

variable [DecidableEq α]
@[simp] theorem mem_leftover : a ∈ leftover V Z ↔ a ∈ V ∧ a ∉ Z.flatten := by
  simp [leftover]
theorem Pieces.finish (h : Pieces V Z) (hd : V.Nodup) (ha : a ∈ leftover V Z) :
    Grouping V (leftover V Z::Z) := by
  have hq : ∀ B ∈ Z, ∀ b ∈ leftover V Z, b ∉ B :=
    fun B hb b hr hx => (mem_leftover.mp hr).2 (List.mem_flatten.mpr ⟨B,hb,hx⟩)
  refine ⟨List.nodup_cons.mpr ⟨fun hm => hq _ hm _ ha ha,h.unique⟩,?_,?_,?_,?_⟩
  · intro A hA
    rcases List.mem_cons.mp hA with rfl|he
    · exact ⟨a,ha⟩
    · exact h.nonempty _ he
  · intro A hA
    rcases List.mem_cons.mp hA with rfl|he
    · exact Subfamily.filtered hd _
    · exact h.within _ he
  · intro v hv
    by_cases hm : v ∈ Z.flatten
    · obtain ⟨B,hb,hv'⟩ := List.mem_flatten.mp hm
      exact ⟨B,List.mem_cons_of_mem _ hb,hv'⟩
    · exact ⟨_,List.mem_cons_self,mem_leftover.mpr ⟨hv,hm⟩⟩
  · intro A hA B hB v hv hw
    rcases List.mem_cons.mp hA with rfl|he <;> rcases List.mem_cons.mp hB with rfl|hf
    · rfl
    · exact False.elim (hq _ hf _ hv hw)
    · exact False.elim (hq _ he _ hw hv)
    · exact h.separate _ he _ hf _ hv hw
end ConstrainedForest
