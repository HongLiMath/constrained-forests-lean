import MinimumAtoms
/-! Use the standard Euler circuit algorithm only on the even quotient multigraph. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} (V : List α) (G : Graph α) (X Y : BSet α)

def steps : α → List α → Graph α
  | _,[] => []
  | a,b::bs => (a,b)::steps b bs

inductive Reorient : Graph α → Graph α → Prop
  | nil : Reorient [] []
  | cons {a b : Edge α} {T S : Graph α} : a=b ∨ a=b.swap → Reorient T S → Reorient (a::T) (b::S)

def Reordered (G T : Graph α) : Prop :=
  ∃ S, G.Perm S ∧ Reorient T S

abbrev CircuitFinder := List (List Bool) → Graph (List Bool) → List Bool → List (List Bool)

/-- Hierholzer's theorem. Only the edge usage of the returned circuit is needed. -/
def Hierholzer (E : CircuitFinder) : Prop :=
  ∀ V G a, a ∈ V → Supported V G → Connected V G →
    (∀ v ∈ V, incidence G (fun i => decide (i=v)) % 2=0) →
    (∀ v ∈ V, v ∈ a::E V G a) ∧ Reordered G (steps a (E V G a))

variable {V G X Y} {T S : Graph α} {e f : Edge α} {x y z : α}

variable {U : List (BSet α)}
theorem width_reorient (h : Reorient G T)
    (X : BSet α) : width G X=width T X := by
  induction h with
  | nil => rfl
  | @cons a b _ _ he _ ih =>
    rw [width_cons,width_cons,ih]
    rcases he with rfl|rfl
    · rfl
    · unfold straddles; simp [bne_comm]

theorem Reordered.width_eq (h : Reordered G T) (X : BSet α) : width T X=width G X := by
  obtain ⟨S,hp,hr⟩ := h
  exact (width_reorient hr X).trans (hp.symm.filter _).length_eq

theorem Thick.tour {E : CircuitFinder} (h : Thick V G) (he : Hierholzer E)
    (hx : x ∈ V) (hu : ∀ A ∈ U, width G A ≤ 2) :
    let p := pattern U
    let vs := E (V.map p) (projectEdges p G) (p x)
    (∀ u ∈ V, p u ∈ p x::vs) ∧
    ∀ X ∈ U, ∃ A, (∀ u, A (p u)=X u) ∧ width (steps (p x) vs) A=width G X := by
  let p := pattern U
  have hm := he (V.map p) (projectEdges p G) (p x)
    (List.mem_map.mpr ⟨x,hx,rfl⟩) (h.support.image p) (h.connected.image p)
    (by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      rw [image_inc]
      exact h.atom hu hb)
  refine ⟨fun u hv => hm.1 _ (List.mem_map.mpr ⟨u,hv,rfl⟩),?_⟩
  classical
  intro X ha
  let A : BSet (List Bool) := fun y => decide (∃ b, p b=y ∧ X b=true)
  have hl : ∀ u, A (p u) = X u := by
    intro u
    apply Bool.eq_iff_iff.mpr
    rw [show A (p u)=true ↔ _ from decide_eq_true_iff]
    exact ⟨fun ⟨_,hb,hv⟩ => (pattern_eq.mp hb X ha).symm.trans hv,
      fun h' => ⟨u,rfl,h'⟩⟩
  refine ⟨A,hl,?_⟩
  rw [hm.2.width_eq,image_width]
  exact congrArg (width G) (funext hl)
end ConstrainedForest.FG
