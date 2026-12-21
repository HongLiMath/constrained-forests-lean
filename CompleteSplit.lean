import TraceMarks
/-! Exhaustion of nonterminal incidences. A number of steps bounded
by the initial list length suffices; loops remain in the record. -/
set_option autoImplicit false
namespace ConstrainedForest.Off
variable {n m : Nat}
def Complete (G : Net n m) (T : BSet (Node n)) : Prop :=
  ∀ p ∈ G, p.src ≠ p.dst → T p.src = true ∧ T p.dst = true

def loose (T : BSet (Node n)) : Net n m → Option (Node n)
  | [] => none
  | p :: G => if p.src = p.dst then loose T G
    else if T p.src = false then some p.src
    else if T p.dst = false then some p.dst else loose T G

theorem loose_prop (T : BSet (Node n)) (G : Net n m) :
    (loose T G = none → Complete G T) ∧
    ∀ x, loose T G = some x → Present G x ∧ T x = false := by
  induction G with
  | nil => simp [loose,Complete]
  | cons p G ih =>
    constructor
    · intro h q hq hne
      rcases List.mem_cons.mp hq with rfl | hq
      · simp [loose,hne] at h
        grind
      · apply ih.1 _ _ hq hne
        unfold loose at h
        split at h
        · exact h
        · split at h
          · contradiction
          · split at h
            · contradiction
            · exact h
    · intro x hx
      have next : loose T G = some x → Present (p::G) x ∧ T x = false := by
        intro he
        obtain ⟨⟨q,hq,hn,hs⟩,ht⟩ := ih.2 _ he
        exact ⟨⟨q,List.mem_cons_of_mem _ hq,hn,hs⟩,ht⟩
      unfold loose at hx
      split at hx
      · exact next hx
      next hn =>
        split at hx
        next he =>
          cases hx
          exact ⟨⟨_,List.mem_cons_self,hn,.inl rfl⟩,he⟩
        split at hx
        next he =>
          cases hx
          exact ⟨⟨_,List.mem_cons_self,hn,.inr rfl⟩,he⟩
        exact next hx

def iterate (split : SplitOne) (T : BSet (Node n)) : Nat → Net n m → Net n m
  | 0, G => G
  | i+1, G => match loose T G with
    | none => G
    | some x => iterate split T i (split G x).next

def run (split : SplitOne) (T : BSet (Node n)) (G : Net n m) :=
  iterate split T G.length G

theorem iterate_spec {split : SplitOne} (hm : Mader split) (T : BSet (Node n))
    {G : Net n m} {i : Nat} (he : Euler G) (hi : G.length ≤ i) :
    let H := iterate split T i G
    Euler H ∧ Complete H T ∧ Reduction G H T := by
  induction i generalizing G with
  | zero =>
    have hg := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hi)
    subst G
    exact ⟨he,by simp [iterate,Complete],.id _ _⟩
  | succ i ih =>
    simp only [iterate]
    split
    next hn => exact ⟨he,(loose_prop T G).1 hn,.id _ _⟩
    next x hx =>
      obtain ⟨hx1,hx2⟩ := (loose_prop T G).2 x hx
      have hd := hm G x he hx1
      obtain ⟨he',hc,hr⟩ := ih (hd.even he) (by have := hd.shorter; omega)
      exact ⟨he',hc,(hd.reduction hx2).trans hr⟩

theorem run_spec {split : SplitOne} (hm : Mader split) (T : BSet (Node n))
    {G : Net n m} (he : Euler G) :
    let H := run split T G
    Euler H ∧ Complete H T ∧ Reduction G H T :=
  iterate_spec hm T he (Nat.le_refl _)

end ConstrainedForest.Off
#print axioms ConstrainedForest.Off.run_spec
