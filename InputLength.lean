import BinaryInstances
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! A size measure independent of program tapes. It counts vertices, edges and the binary numerator and denominator lengths of the input prices. Even omitting endpoints from this measure only incurs a polynomial overhead. -/
def inputLength (I : Instance) :=
  I.n+I.m+((List.ofFn I.price).map rsize).sum

def inputLimit (n : Nat) := 2*n+1+2*(n*(n+5)+1)+(n+1)+3
theorem limit_poly : Polynomial inputLimit := by
  have hv := Polynomial.var
  have ha := ((Polynomial.const 2).mul hv).add (.const 1)
  have hb := (Polynomial.const 2).mul ((hv.mul (hv.add (.const 5))).add (.const 1))
  exact ((ha.add hb).add (hv.add (.const 1))).add (.const 3)

theorem vertices_length (n : Nat) : (pack (List.replicate n .nil)).size = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,pack,Word.size,Word.size,ih]
    omega
theorem fractions_length (s : List Rat) :
    (arr Word.frac s).size = (s.map rsize).sum+s.length+1 := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [arr_cons,Word.size,Word.size,ih,List.map_cons,List.sum_cons,List.length_cons]
    omega
theorem endpoints_length {n m : Nat} (v : Fin m → Fin n) :
    (endpointArray v).size ≤ m*(n+5)+1 := by
  let xs := List.ofFn (fun j => ((v j).val : Rat))
  have he : ∀ x ∈ xs, (Word.frac x).size ≤ n+4 := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact Nat.le_trans (nat_size _) (Nat.add_le_add_right (Nat.le_of_lt (v i).isLt) _)
  simpa only [xs,List.length_ofFn] using arr_le .frac xs _ he

theorem input_bound (I : Instance) : (binaryData I).size ≤ inputLimit (inputLength I) := by
  let n := inputLength I
  have hn : I.n ≤ n := by unfold n inputLength; omega
  have hm : I.m ≤ n := by unfold n inputLength; omega
  have hp := Nat.add_le_add_right (Nat.mul_le_mul hm (Nat.add_le_add_right hn 5)) 1
  have hl := Nat.le_trans (endpoints_length I.left) hp
  have hr := Nat.le_trans (endpoints_length I.right) hp
  have he : (arr Word.frac (List.ofFn I.price)).size ≤ n+1 := by
    rw [fractions_length,List.length_ofFn]
    unfold n inputLength
    omega
  change (binaryData I).size ≤ inputLimit n
  simp only [binaryData,Word.size,vertices_length,inputLimit]
  omega

theorem Program.on_graphs (p : Program) (d : Nat) :
    ∃ C k : Nat, ∀ I : Instance, (p.run d (requirement I) (binaryData I)).work ≤
      C*(inputLength I+1)^k := by
  obtain ⟨f,hf,h⟩ := p.metered d
  obtain ⟨C,k,hc⟩ := (hf.comp limit_poly).degree
  exact ⟨C,k,fun I => Nat.le_trans (Bill.spent (h _ _))
    (Nat.le_trans (hf.mono (input_bound I)) (hc _))⟩
#print axioms Program.on_graphs
end ConstrainedForest.PT
