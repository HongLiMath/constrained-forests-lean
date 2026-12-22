import ExactRows
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.Instance
open BSet
/-! An explicit search over vertex pairs recovers an actual partition
even if the original three groups did not cover all vertices. -/
variable {I : Instance}
namespace Packing
variable {l : Nat} (P : I.Packing l)
theorem four_cuts {x : I.Point} (hx : I.inBox x) (hc : I.Fractional x) (hu : I.f P.occupied=true) :
    (l:Rat)+1 ≤ 2*rs (List.finRange I.m) (fun i => x i*ind (P.hits i)) := by
  have hi := rs_mono_fin (f:=fun _ : Fin l => (1:Rat))
    (h:=fun i => I.capY x (P.part i)) (fun i => hc _ (P.required i))
  rw [rs_const,List.length_finRange,Rat.mul_one] at hi
  have hz := hc _ hu
  rw [I.capY_sum] at hz
  simp only [capY_sum] at hi
  rw [rs_swap (f:=fun i e => x e*ind (I.cutBit (P.part i) e))] at hi
  apply Rat.le_trans (price_add hi hz)
  rw [←rs_add,←rs_smul]
  apply rs_mono_fin
  intro d
  rw [rs_smul,← P.num_cast,←Rat.mul_add]
  have ht := Rat.mul_le_mul_of_nonneg_left (P.four_hits d) (hx d).1
  exact Rat.le_trans ht (by grind)


theorem firstTwo (Q : I.Packing 3) {x : I.Point} (hx : I.inBox x)
    (hc : I.Fractional x) (hv : Q.triple.violated x) :
    I.f (compl (cup (Q.part 0) (Q.part 1)))=true ∧
      I.partitionWeight x (Q.part 0) (Q.part 1) < 2 := by
  simp only [Row.violated,Row.dot,triple,bit_cast,Rat.natCast_ofNat] at hv
  constructor
  · rw [I.proper.symm]
    cases he : I.f (cup (Q.part 0) (Q.part 1)) with
    | true => rfl
    | false =>
      have hd : disj (cup (Q.part 0) (Q.part 1)) (Q.part 2) := by
        intro v h
        rcases Bool.or_eq_true _ _ |>.mp h with h|h
        · exact Q.apart_three (by decide) v h
        · exact Q.apart_three (by decide) v h
      have hu : I.f Q.occupied=true := by
        rw [Q.occupied_three,I.proper.add he hd,Q.required]
      have hh := Q.four_cuts hx hc hu
      simp only [Rat.natCast_ofNat] at hh
      grind
  · apply le_lt _ hv
    apply rs_mono_fin
    intro d
    apply Rat.mul_le_mul_of_nonneg_left _ (hx d).1
    apply ind_mono
    rw [Q.touched,Bool.or_eq_true]
    rintro (h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩

theorem findPartition (Q : I.Packing 3) {x : I.Point} (hx : I.inBox x)
    (hc : I.Fractional x) (hv : Q.triple.violated x) :
    Q.triple.pair x ≠ none := by
  obtain ⟨v,T,he⟩ := Q.refineTriple
  have ht : T.triple.violated x := le_lt (Q.refineBound hx T v he) hv
  obtain ⟨hz,hp⟩ := T.firstTwo hx hc ht
  let p := (v 0,v 1)
  have hd : T.part 0 (v 1)=false := by
    have hs : T.part 1 (v 1)=true := by rw [he]; exact (I.components _).refl _
    exact T.apart_three (by decide) _ hs
  have hh := T.required 0
  have hg := T.required 1
  rw [he] at hd hh hg hz hp
  have h : Q.triple.accepts x p = true := by
    simp only [Row.accepts,Row.face,p,partitionRow_dot,Bool.and_eq_true,
      Bool.not_eq_true',decide_eq_true_eq]
    exact ⟨⟨⟨⟨hd,hh⟩,hg⟩,hz⟩,hp⟩
  have hm : p ∈ Kruskal.allPairs I.n := by simp [p,Kruskal.allPairs,mem_all]
  intro ho
  exact List.find?_eq_none.mp ho p hm h
end Packing

theorem Row.normalize_spec {r : I.Row} {x : I.Point}
    (hx : I.inBox x) (hc : I.Fractional x) (hr : I.PaperRow r) (hv : r.violated x) :
    I.OriginalRow (r.normalize x) ∧ (r.normalize x).violated x := by
  unfold normalize
  cases h : r.pair x with
  | some p => exact r.accepted h
  | none =>
    cases hr with
    | cut A ha => exact ⟨.cut A ha,hv⟩
    | incompat P hl => exact ⟨.incompat P hl,hv⟩
    | triple P => exact False.elim (P.findPartition hx hc hv h)
#print axioms Row.normalize_spec
end ConstrainedForest.Instance
