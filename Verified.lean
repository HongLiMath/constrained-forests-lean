import InputLength
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! The full oracle theorem. The two hypotheses list the independent mathematical results and the uniform running-time requirements for the external solvers. The deterministic program receives only the binary graph and the value oracle. Its work bound is uniform over all instances. -/
open Instance
set_option maxHeartbeats 1000000

theorem none_iff {I : Instance} {o : Option I.Forest} :
    answer I o = answer I none ↔ o = none := by
  cases o <;> simp [answer,packOpt,tag]

theorem main {R : Subroutines} (external : R.External) (efficient : Effective R) :
    1 ≤ 2-halfPow (10^39) ∧ 2-halfPow (10^39) < 2 ∧
    ∃ p : Program, ∀ d : Nat, ∃ C k : Nat, ∀ I : Instance,
      let t := p.run d (requirement I) (binaryData I)
      t.work ≤ C*(inputLength I+1)^k ∧
      (t.out = answer I none ↔ ¬∃ G, I.feasible G) ∧
      ((∃ G, I.feasible G) → ∃ F : I.Forest,
        t.out = answer I (some F) ∧ I.feasible F.edges ∧ I.acyclic F.edges ∧
          ∀ G, I.feasible G → I.cost F.edges ≤ (2-halfPow (10^39))*I.cost G) := by
  obtain ⟨p,_,hp⟩ := efficient.program external
  refine ⟨ratio_range.1,ratio_range.2,p,?_⟩
  intro d
  obtain ⟨C,k,hc⟩ := p.on_graphs d
  refine ⟨C,k,?_⟩
  intro I
  refine ⟨hc I,?_,?_⟩
  · rw [hp,none_iff]
    exact R.no_solution I
  intro h
  obtain ⟨F,he,hf,ha,hb⟩ := external.approximation I h
  exact ⟨F,(hp d I).trans (congrArg (answer I) he),hf,ha,hb⟩

#print axioms main
end ConstrainedForest.PT
