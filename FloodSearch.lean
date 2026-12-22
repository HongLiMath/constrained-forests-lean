import FiniteGraph
/-! Grow a component, storing exactly the edges needed to reach it.
The output certifies disconnection or supplies a spanning tree. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} {V : List α} {G T : Graph α} {X Y : BSet α} {e : Edge α}
structure Reached (V : List α) (G : Graph α) (X Y : BSet α) (T : Graph α) : Prop where
  grows : sub X Y
  closed : Stable G Y
  trace : ∀ c, Stable T c → ∀ b, (∀ x, X x = true → c x = b) → ∀ y, Y y = true → c y = b
  size : (V.filter X).length + T.length = (V.filter Y).length
  distinct : T.Nodup
  edges : InSet G T
  fresh : ∀ f ∈ T, ¬(X f.1 = true ∧ X f.2 = true)

theorem Reached.stop (h : Stable G X) : Reached V G X X [] :=
  ⟨sub_refl _,h,fun _ _ _ hh => hh,rfl,by simp,by simp [InSet],by simp⟩

theorem all_marked (h : V.length ≤ (V.filter X).length) : ∀ v ∈ V, X v = true := by
  induction V with
  | nil => simp
  | cons a V ih =>
    rw [List.filter_cons] at h
    split at h
    next ha =>
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact ha
      · exact ih (Nat.le_of_succ_le_succ h) _ hv
    next =>
      have := List.length_filter_le X V
      rw [List.length_cons] at h
      omega

variable [DecidableEq α]
theorem Reached.step (hd : V.Nodup) (hs : Supported V G) (he : e ∈ G)
    (hx : straddles X e = true) (ht : Reached V G (raised X (far X e)) Y T) :
    Reached V G X Y (e::T) := by
  obtain ⟨hu,hv⟩ := sides hx
  have ha : Adj G (near X e) (far X e) :=
    (orientation X e).imp (fun hh => by rw [hh]; exact he) (fun hh => by rw [hh]; exact he)
  have hm := (ha.vertices hs).2
  have hsub : sub X (raised X (far X e)) := fun x hh => by simp [raised,hh]
  refine ⟨sub_trans hsub ht.grows,ht.closed,?_,?_,?_,?_,?_⟩
  · intro c hc b hb
    apply ht.trace c (hc.subset (fun _ hi => List.mem_cons_of_mem _ hi)) b
    intro v hv'
    rcases Bool.or_eq_true _ _ |>.mp hv' with h1|h2
    · exact hb _ h1
    · rw [of_decide_eq_true h2,← hb _ hu]
      have hg : Adj (e::T) (near X e) (far X e) :=
        (orientation X e).imp (fun hh => List.mem_cons.mpr (.inl hh))
          (fun hh => List.mem_cons.mpr (.inl hh))
      exact (hg.equal hc).symm
  · have hl := ht.size
    rw [raise_count hd hm hv] at hl
    rw [List.length_cons]
    omega
  · apply List.nodup_cons.mpr
    refine ⟨fun hi => ht.fresh _ hi ?_,ht.distinct⟩
    unfold raised far
    unfold straddles at hx
    split <;> grind
  · intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact he
    · exact ht.edges _ hf
  · intro f hf ht'
    rcases List.mem_cons.mp hf with rfl|hf
    · simp [straddles,ht'] at hx
    · exact ht.fresh _ hf ⟨hsub _ ht'.1,hsub _ ht'.2⟩

def flood (G : Graph α) : Nat → BSet α → BSet α × Graph α
  | 0, X => (X,[])
  | k+1,X =>
    match G.find? (straddles X) with
    | none => (X,[])
    | some e =>
      let r := flood G k (raised X (far X e))
      (r.1,e::r.2)

theorem flood_spec (hd : V.Nodup) (hs : Supported V G) {k : Nat}
    (hk : V.length ≤ (V.filter X).length+k) :
    Reached V G X (flood G k X).1 (flood G k X).2 := by
  induction k generalizing X with
  | zero =>
    apply Reached.stop
    intro e he
    exact (all_marked hk _ (hs _ he).1).trans (all_marked hk _ (hs _ he).2).symm
  | succ k ih =>
    rw [flood]
    split
    next hh =>
      apply Reached.stop
      intro i hi
      have hh' := List.find?_eq_none.mp hh _ hi
      simpa [straddles] using hh'
    next e hh =>
      have he := List.mem_of_find?_eq_some hh
      have hu := List.find?_some hh
      apply Reached.step hd hs he hu
      apply ih
      have ha : Adj G (near X e) (far X e) :=
        (orientation X e).imp (fun hh => by rw [hh]; exact he) (fun hh => by rw [hh]; exact he)
      rw [raise_count hd (ha.vertices hs).2 (sides hu).2]
      omega
end ConstrainedForest.FG
