import KeptBridges
/-! Independent alterations on disjoint runs. A local check covers
precisely the tree edges touching a partially deleted slot. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
variable {α : Type} {C R : List (List α)} {V W U P Q : List α}
    {G : Graph α} {T : Graph (List α)} {a b : α}
    {S : List (List (List α))} {f : List α → List α}

def Protects (G : Graph α) (T : Graph (List α)) (R : List (List α)) (U : List α) :=
  ∀ P ∈ R, ∀ a ∈ P, a ∈ U → ∀ Q, Adj T P Q → Q ∈ R ∧
    ∃ x ∈ P, x ∉ U ∧ ∃ y ∈ Q, y ∉ U ∧ Adj G x y

variable [DecidableEq α]
def afterRuns (V : List α) (S : List (List (List α))) (f : List α → List α) :=
  leftover V ((S.map List.flatten).map f)

theorem run_kept (hc : Grouping V C) (hs : Pieces C S)
    (hf : ∀ R ∈ S, Subfamily R.flatten (f R.flatten))
    (hp : ∀ R ∈ S, Protects G T R (f R.flatten))
    (hm : P ∈ C) (hx : a ∈ P) (hn : a ∉ afterRuns V S f) (he : Adj T P Q) :
    Retains G (afterRuns V S f) P Q := by
  have hv := (hc.within _ hm).incl _ hx
  have hu : a ∈ ((S.map List.flatten).map f).flatten :=
    Classical.byContradiction fun h => hn (mem_leftover.mpr ⟨hv,h⟩)
  obtain ⟨X,hX,ha⟩ := List.mem_flatten.mp hu
  obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hX
  obtain ⟨D,hd,rfl⟩ := List.mem_map.mp hR
  have hP := hc.pieces.from_flat hm hx (hs.within D hd).incl ((hf D hd).incl _ ha)
  obtain ⟨hQ,x,hx',hnx,y,hy',hny,hxy⟩ := hp D hd P hP a hx ha Q he
  have ht : ∀ A ∈ S.map List.flatten, Subfamily A (f A) := by
    intro A hA
    obtain ⟨L,hL,rfl⟩ := List.mem_map.mp hA
    exact hf _ hL
  have hk := fun {z : α} (hz : z ∈ D.flatten) => (hc.pieces.nested hs).only ht hR hz
  exact ⟨x,hx',(hk (List.mem_flatten.mpr ⟨P,hP,hx'⟩)).mpr hnx,
    y,hy',(hk (List.mem_flatten.mpr ⟨Q,hQ,hy'⟩)).mpr hny,hxy⟩

theorem after_joins (hc : Grouping V C) (hs : Pieces C S)
    (hf : ∀ R ∈ S, Subfamily R.flatten (f R.flatten))
    (hp : ∀ R ∈ S, Protects G T R (f R.flatten))
    (ht : Within C (FG.contract C G) T)
    (hd : ∀ P ∈ C, Clique G P) : Joins (afterRuns V S f) G := by
  apply slots_join hc ht.tree (fun _ ha => (mem_leftover.mp ha).1) hd
  intro P Q he
  obtain ⟨hP,hQ,_,hh⟩ := contract_adj.mp (ht.in_graph he)
  obtain ⟨x,hx,y,hy,hxy⟩ := touches_iff.mp hh
  by_cases hv : x ∈ afterRuns V S f
  · by_cases hw : y ∈ afterRuns V S f
    · exact ⟨x,hx,hv,y,hy,hw,hxy⟩
    · exact (run_kept hc hs hf hp hQ hy hw he.symm).symm
  · exact run_kept hc hs hf hp hP hx hv he
end ConstrainedForest.FG
