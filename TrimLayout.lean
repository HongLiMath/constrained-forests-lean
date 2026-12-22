import TernaryBook
/-! Recursive splitting gives a bounded-arity realization in the absence of an avoiding pair. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open Planar BSet FG Strata
variable {n : Nat} {P A B D : Mask n} {V S U W : List (Mask n)} {G : FG.Graph (Mask n)}
    {L R : Book n} {p e t : Rat} {w : Mask n → Mask n → Rat} {h : Mask n → Rat}
    {tip ok : Mask n → Prop} {rule : Branch n → Prop} {q : Branch n} {k : Nat}

structure TrimData (P : Mask n) (V : List (Mask n)) (G : FG.Graph (Mask n))
    (h : Mask n → Rat) (w : Mask n → Mask n → Rat) (t : Rat) (tip ok : Mask n → Prop) :
    Prop where
  graph : Sparse V h w G t
  blocked : ¬Evades V (safeEdges V G) 2
  parts : Division P V
  ends : ∀ A ∈ V, tip A ∧ ok A
  small : ∀ U, Subfamily V U → (∃ A, A ∈ U) → cut h w U ≤ 2+3*t → ok (unite U)
  sum : rs V (fun a => h a-2) ≤ t

namespace TrimData
variable (d : TrimData P V G h w t tip ok)
include d
theorem below (hs : Subfamily V S) (hn : ∃ A, A ∈ S) (hb : weight h w G S ≤ 2+3*t) :
    ok (unite S) :=
  d.small _ hs hn (Rat.le_trans (d.graph.cut_le_weight hs G) hb)
theorem build (hs : Subfamily V S) (hn : ∃ A, A ∈ S) (hb : weight h w G S ≤ 2+3*t)
    (hk : S.length ≤ k) :
    Layout tip (Capped p 21 ok) (unite S) (trim p G k S) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨A,ha⟩ := hn
    have := List.length_pos_of_mem ha
    omega
  | succ k ih =>
    rw [trim]
    split
    next hl =>
      exact Layout.fan (d.parts.limit hs) hn (fun _ => ⟨rfl,hl,d.below hs hn hb,
        fun _ ha => (d.ends _ (hs.incl _ ha)).2⟩) (fun _ ha => (d.ends _ (hs.incl _ ha)).1)
    next hl =>
      obtain ⟨A,ha⟩ := d.graph.find_pivot d.blocked hs (by omega)
      rw [ha]
      obtain ⟨hx,hj⟩ := pivot_failure hs.unique ha
      have ht := without_sub hs.unique A
      have hp := side_split ht.unique hj
      obtain ⟨h1,h2⟩ := d.graph.branches_pay hs hx hp
      have h3 := (hs.trans ht).trans hp.left
      have h4 := (hs.trans ht).trans hp.right
      have hd := (d.parts.limit hs).grouping (hp.pivot_group hs.unique hx)
      simp only [List.map_cons,List.map_nil,unite_single] at hd
      have hl' := hp.smaller
      have hlen := ht.size
      apply ternary_layout hd _ (d.ends _ (hs.incl _ hx)).1
        (ih h3 hp.a (Rat.le_trans h1 hb) (by omega)) (ih h4 hp.b (Rat.le_trans h2 hb) (by omega))
      refine ⟨rfl,by simp,d.below hs hn hb,?_⟩
      intro B hB
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
      rcases hB with rfl|rfl|rfl
      · exact (d.ends _ (hs.incl _ hx)).2
      · exact d.below h3 hp.a (Rat.le_trans h1 hb)
      · exact d.below h4 hp.b (Rat.le_trans h2 hb)

theorem layout (hn : ∃ A, A ∈ V) :
    Layout tip (Capped p 21 ok) P (trim p G V.length V) := by
  have ht := d.build (p:=p) ⟨d.graph.unique,whole _⟩ hn (d.graph.weight_bound d.sum) (Nat.le_refl _)
  rwa [d.parts.united] at ht
end TrimData
#print axioms TrimData.layout
end ConstrainedForest.Cuts
