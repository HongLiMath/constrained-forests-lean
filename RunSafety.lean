import Bilateral
/-! The spared matching edge joins both outer slots. Any potentially
affected tree edge lies on this three-edge path. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
variable {α : Type} [DecidableEq α] {V U A B C D : List α}
    {G : Graph α} {T : Graph (List α)} {a b c d : α}

theorem run_safe (hs : Pieces V [A,B,C,D]) (ha : a ∈ B) (hb : b ∈ B)
    (hc : c ∈ C) (hd : d ∈ C) (hab : a ≠ b) (hcd : c ≠ d)
    (hu : InSet [a,c] U) (hB : degree T B=2) (hC : degree T C=2)
    (h1 : Adj T A B) (h2 : Adj T B C) (h3 : Adj T C D)
    (hl : ∃ x ∈ A, Adj G b x) (hr : ∃ x ∈ D, Adj G d x) (hm : Adj G b d) :
    Protects G T [A,B,C,D] U := by
  have hne := hs.unique
  simp only [List.nodup_cons,List.mem_cons,not_or] at hne
  have hmA : A ∈ [A,B,C,D] := by simp
  have hmB : B ∈ [A,B,C,D] := by simp
  have hmC : C ∈ [A,B,C,D] := by simp
  have hmD : D ∈ [A,B,C,D] := by simp
  have hh : ∀ P ∈ [A,B,C,D], ∀ z ∈ P, z ∈ U → (P=B ∧ z=a) ∨ (P=C ∧ z=c) := by
    intro P hp z hz hw
    rcases (show z=a ∨ z=c by simpa using hu _ hw) with rfl|rfl
    · exact .inl ⟨hs.separate _ hp _ hmB _ hz ha,rfl⟩
    · exact .inr ⟨hs.separate _ hp _ hmC _ hz hc,rfl⟩
  obtain ⟨x,hx,hbx⟩ := hl
  obtain ⟨y,hy,hdy⟩ := hr
  have hn1 : b ∉ U := by intro h; have := hh _ hmB b hb h; grind
  have hn2 : d ∉ U := by intro h; have := hh _ hmC d hd h; grind
  have hnx : x ∉ U := by intro h; have := hh _ hmA x hx h; grind
  have hny : y ∉ U := by intro h; have := hh _ hmD y hy h; grind
  intro P hp z hz hw Q he
  rcases hh P hp z hz hw with ⟨rfl,_⟩|⟨rfl,_⟩
  · rcases two_neighbors hB h1.symm h2 (by grind) he with rfl|rfl
    · exact ⟨hmA,b,hb,hn1,x,hx,hnx,hbx⟩
    · exact ⟨hmC,b,hb,hn1,d,hd,hn2,hm⟩
  · rcases two_neighbors hC h2.symm h3 (by grind) he with rfl|rfl
    · exact ⟨hmB,d,hd,hn2,b,hb,hn1,hm.symm⟩
    · exact ⟨hmD,d,hd,hn2,y,hy,hny,hdy⟩
end ConstrainedForest.FG
