import StableRoom
/-! Contract one child family to a single new child while keeping all other children unchanged. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open Planar BSet FG Strata
variable {n : Nat} {P A B D : Mask n} {V S U W : List (Mask n)} {G : FG.Graph (Mask n)}
    {L R : Book n} {p e t : Rat} {w : Mask n → Mask n → Rat} {h : Mask n → Rat}
    {tip ok : Mask n → Prop} {rule : Branch n → Prop} {q : Branch n} {k : Nat}

def shrink (V S : List (Mask n)) := removePath V S ++ [unite S]

theorem shrink_division (hd : Division P V) (hs : Subfamily V S) (hn : ∃ A, A ∈ S) :
    Division P (shrink V S) := by
  have hp := (Pieces.empty V).prepend hs hn (by simp)
  have hh := hd.grouping (hp.singles hd.unique)
  have h1 : leftover V [S] = removePath V S := by simp [leftover,removePath]
  have h2 : (fun x : Mask n => unite [x]) = id := funext unite_single
  simpa only [withSingles,h1,List.map_append,List.map_map,Function.comp_def,h2,
    List.map_id,List.map_cons,List.map_nil,shrink] using hh

theorem shrink_size (hd : V.Nodup) (hs : Subfamily V S) :
    (shrink V S).length + S.length = V.length+1 := by
  rw [shrink,List.length_append,List.length_singleton]
  have := remove_length hd hs
  omega

theorem shrink_many (hd : V.Nodup) (hs : Subfamily V S) (hm : 2 ≤ S.length)
    (hl : S.length < V.length) : 2 ≤ (shrink V S).length ∧ (shrink V S).length < V.length := by
  have := shrink_size hd hs
  omega

theorem same_union (hd : Division P V) (hs : Subfamily V S) (hl : V.length ≤ S.length) :
    unite S=P := by
  have hr := remove_length hd.unique hs
  have he : removePath V S=[] := List.eq_nil_of_length_eq_zero (by omega)
  have hi : InSet S V := by
    intro a ha
    apply Decidable.byContradiction
    intro hn
    have hh : a ∈ removePath V S := mem_removePath.mpr ⟨ha,hn⟩
    rw [he] at hh
    contradiction
  rw [←hd.united]
  exact BSet.ext fun i => ⟨unite_included hs.incl i,unite_included hi i⟩
end ConstrainedForest.Cuts
