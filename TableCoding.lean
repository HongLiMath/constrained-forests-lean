import VectorCoding
/-! Tables over finite index sets can be cached before each dynamic programming step. -/
set_option autoImplicit false
namespace ConstrainedForest.PT
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

variable {n : X.dom → Nat}
theorem Ok.fn {a : ∀ i, Fin (n i) → A i} (hn : WI X n) (h : Ok ((kFin X n).arr K) a) :
    Ok K.seq (fun i => List.ofFn (a i)) := by
  apply Ok.seq
  · simpa using hn
  intro Y f j hj he
  have hl : ∀ i, j i < n (f i) := by simpa using he
  have hp : Ok ((kFin X n).pre f) (fun i => (⟨j i,hl i⟩ : Fin (n (f i)))) := hj
  have hh : Ok (((kFin X n).pre f).arr (K.pre f)) (fun i => a (f i)) := h.weaken f
  exact (Ok.app (v:=fun i => a (f i)) @hh hp).congr fun i => by simp

theorem Ok.fromFn {a : ∀ i, Fin (n i) → A i} (h : Ok K.seq (fun i => List.ofFn (a i))) :
    Ok ((kFin X n).arr K) a := by
  apply Ok.lam
  intro Y f j hj
  have he : ∀ i, (j i).val < (List.ofFn (a (f i))).length := fun i => by simp
  have hh : Ok (K.pre f).seq (fun i => List.ofFn (a (f i))) := h.weaken f
  exact (hh.get (j:=fun i => (j i).val) hj he).congr (fun i => by simp)

def Codec.fn (c : Codec K) {n : X.dom → Nat} (hn : WI X n) : Codec ((kFin X n).arr K) where
  enc i a := c.seq.enc i (List.ofFn a)
  inj i a b h := by
    have h' := c.seq.inj i _ _ h
    funext v
    have he := congrArg (fun xs : List (A i) => xs[v.val]?) h'
    simpa using he
  iso {Y} f a := by
    rw [← c.seq.iso f (fun i => List.ofFn (a i))]
    exact ⟨fun h => Ok.fn (K:=K.pre f) (n:=fun i => n (f i)) (hn.pull f) h,
      Ok.fromFn (K:=K.pre f) (n:=fun i => n (f i))⟩
end ConstrainedForest.PT
