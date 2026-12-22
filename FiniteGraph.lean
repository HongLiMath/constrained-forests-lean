import PairRelease
/-! Finite undirected graphs with an arbitrary vertex type. Edge
orientations are only for storage. Connectivity is expressed by cuts. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type}
abbrev Edge (α : Type) := α × α
abbrev Graph (α : Type) := List (Edge α)
def Supported (V : List α) (G : Graph α) := ∀ e ∈ G, e.1 ∈ V ∧ e.2 ∈ V
def Stable (G : Graph α) (X : BSet α) := ∀ e ∈ G, X e.1 = X e.2
def Constant (V : List α) (X : BSet α) := ∀ a ∈ V, ∀ b ∈ V, X a = X b
def Connected (V : List α) (G : Graph α) := ∀ X, Stable G X → Constant V X
def Adj (G : Graph α) (a b : α) := (a,b) ∈ G ∨ (b,a) ∈ G
structure Tree (V : List α) (G : Graph α) : Prop where
  unique : V.Nodup
  support : Supported V G
  connected : Connected V G
  size : G.length+1 = V.length

variable {V : List α} {G T : Graph α} {X : BSet α} {a b c : α}
theorem Adj.symm (h : Adj G a b) : Adj G b a := Or.symm h
theorem Adj.mono (h : Adj G a b) (hs : InSet T G) : Adj T a b :=
  h.imp (hs _) (hs _)
theorem Adj.vertices (h : Adj G a b) (hg : Supported V G) : a ∈ V ∧ b ∈ V := by
  rcases h with he|he
  · exact hg _ he
  · exact (hg _ he).symm

theorem Adj.equal (h : Adj G a b) (hx : Stable G X) : X a = X b := by
  rcases h with he|he
  · exact hx _ he
  · exact (hx _ he).symm
theorem Stable.of_adj (h : ∀ a b, Adj G a b → X a = X b) : Stable G X := by
  rintro ⟨a,b⟩ he
  exact h _ _ (.inl he)
theorem Stable.subset (h : Stable G X) (hs : InSet G T) : Stable T X :=
  fun _ he => h _ (hs _ he)
theorem Stable.cons {e : Edge α} (h : Stable G X) (he : X e.1 = X e.2) :
    Stable (e::G) X := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · exact he
  · exact h _ hi
theorem Connected.mono (h : Connected V G) (hs : InSet T G) : Connected V T :=
  fun _ hx => h _ (hx.subset hs)
theorem Supported.mono (h : Supported V G) (hs : InSet G T) : Supported V T :=
  fun _ hi => h _ (hs _ hi)

variable [DecidableEq α]
instance (G : Graph α) (a b : α) : Decidable (Adj G a b) :=
  inferInstanceAs (Decidable ((a,b) ∈ G ∨ (b,a) ∈ G))
def raised (X : BSet α) (a : α) : BSet α := fun v => X v || decide (v=a)
def far (X : BSet α) (e : Edge α) := if X e.1 then e.2 else e.1
def near (X : BSet α) (e : Edge α) := if X e.1 then e.1 else e.2
def straddles (X : BSet α) (e : Edge α) := X e.1 != X e.2

omit [DecidableEq α] in
theorem orientation (X : BSet α) (e : Edge α) :
    (near X e,far X e) = e ∨ (far X e,near X e) = e := by
  unfold near far
  split <;> simp
omit [DecidableEq α] in
theorem sides {e : Edge α} (h : straddles X e = true) :
    X (near X e) = true ∧ X (far X e) = false := by
  unfold straddles at h
  unfold near far; grind

theorem raise_count (hd : V.Nodup) (ha : a ∈ V) (he : X a = false) :
    (V.filter (raised X a)).length = (V.filter X).length + 1 := by
  apply rat_card_eq
  rw [Rat.natCast_add,Rat.natCast_ofNat,← rs_ind,← rs_ind]
  have hh : rs V (fun v => ind (decide (v=a))) = 1 := by
    rw [rs_single hd ha (fun _ _ hn => by simp [hn])]
    simp
  rw [← hh,← rs_add]
  apply rs_congr
  intro v _
  by_cases h : v=a
  · simp [raised,h,he]
  · simp [raised,h]
end ConstrainedForest.FG
