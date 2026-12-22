import GreedySpans
/-! The two short ends together consume at most 8(l₀+10) children. -/
set_option autoImplicit false
namespace ConstrainedForest
def longSpans (n : Nat) (p : Nat → Bool) (l : Nat) :=
  match seekGate p 2 with
  | none => []
  | some i => greedSpans p (2*l-2) n i

structure Tiled (n : Nat) (p : Nat → Bool) (l : Nat) (S : List GatePair) : Prop where
  spec : ∀ a ∈ S, p a.1 = true ∧ p a.2 = true ∧ a.1+l ≤ a.2 ∧
    a.1+2*l-2 ≤ a.2 ∧ a.2 ≤ a.1+2*l+10
  order : S.Pairwise (fun a b => a.2 ≤ b.1)
  tails : n ≤ spanMass S+8*(l+10)
  large : 100 ≤ l

variable {p : Nat → Bool} {n l : Nat} {S : List GatePair}

theorem DenseGaps.tile (h : DenseGaps n p) (hl : 100 ≤ l) :
    Tiled n p l (longSpans n p l) := by
  unfold longSpans
  cases he : seekGate p 2 with
  | none =>
    have hn : ¬ 2+11 ≤ n := by
      intro hx
      obtain ⟨j,hj⟩ := h.seek (by decide : 2 ≤ 2) hx
      simp [he] at hj
    exact ⟨by simp,by simp,by omega,hl⟩
  | some i =>
    obtain ⟨_,hi,hp⟩ := seek_yes he
    obtain ⟨hs,ht⟩ := h.select (m:=2*l-2) (k:=n) (by omega) hp (by omega)
    refine ⟨?_,hs.order,?_,hl⟩
    · intro a ha
      obtain ⟨_,hx,hy,h₁,h₂⟩ := hs.spec a ha
      exact ⟨hx,hy,by omega,by omega,by omega⟩
    · change n ≤ spanMass (greedSpans p (2*l-2) n i)+8*(l+10)
      omega

theorem Tiled.mass (h : Tiled n p l S) : l*S.length ≤ spanMass S := by
  suffices ∀ T : List GatePair, InSet S T → l*T.length ≤ spanMass T from
    this S (fun _ ht => ht)
  intro T
  induction T with
  | nil => simp [spanMass]
  | cons a T ih =>
    intro ht
    have ha := (h.spec a (ht _ (by simp))).2.2.1
    have hx := ih (fun _ hx => ht _ (List.mem_cons_of_mem _ hx))
    simp only [spanMass,List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons] at hx ⊢
    omega
end ConstrainedForest
