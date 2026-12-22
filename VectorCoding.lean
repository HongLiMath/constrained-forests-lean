import DataCoding
/-! Materialize a polynomially long list or a table of polynomially many entries. Conversely, elements can be read by index. -/
set_option autoImplicit false
namespace ConstrainedForest.PT
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

theorem pack_inj {xs ys : List Word} (h : pack xs = pack ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [pack]
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      obtain ⟨h1,h2⟩ := Word.node.inj h
      rw [h1,ih h2]

theorem arr_inj {α : Type} {c : α → Word} (e : ∀ a b, c a=c b → a=b)
    {xs ys : List α} (h : arr c xs = arr c ys) : xs=ys := by
  have he := pack_inj h
  induction xs generalizing ys with
  | nil => simpa using he.symm
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      obtain ⟨h1,h2⟩ := List.cons.inj he
      rw [e _ _ h1,ih (congrArg pack h2) h2]

theorem read_fin {n : X.dom → Nat} (hn : WI X n) {a : ∀ i, Fin (n i) → Word}
    (h : ∀ {Y : Scope} (f : Y ⟶ₚ X) (j : ∀ i, Fin (n (f i))), WI Y (fun i => (j i).val) →
      Read Y (fun i => a (f i) (j i))) : Read X (fun i => pack (List.ofFn (a i))) := by
  apply Read.tab hn
  let t := fun (i : X.dom) (x : Fin (n i)) => Word.count x.val
  exact h (Map.forget (X:=X) t) (fun i => i.2) (Read.extra (X:=X) t)

theorem access {xs : X.dom → List Word} {n : X.dom → Nat}
    (hx : Read X (fun i => pack (xs i))) (hn : WI X n)
    (h : ∀ i, n i < (xs i).length) : Read X (fun i => (xs i)[n i]'(h i)) := by
  apply (Read.two (a:=xs) (b:=n) Two.index hx hn).change
  intro i
  simp [List.getElem?_eq_getElem (h i)]

theorem indexed {xs : X.dom → List Word} (hn : WI X (fun i => (xs i).length))
    (h : ∀ {Y : Scope} (f : Y ⟶ₚ X) (j : Y.dom → Nat), WI Y j →
      ∀ hj : ∀ i, j i < (xs (f i)).length,
        Read Y (fun i => (xs (f i))[j i]'(hj i))) : Read X (fun i => pack (xs i)) := by
  have hv := read_fin hn (a:=fun i j => (xs i).get j)
    (fun g j hj => h g _ hj (fun i => (j i).isLt))
  apply hv.change
  intro i
  apply congrArg pack
  apply List.ext_getElem <;> simp

namespace Codec
def seq (c : Codec K) : Codec K.seq where
  enc i := arr (c.enc i)
  inj i _ _ := arr_inj (c.inj i)
  iso {Y} f a := by
    let q := fun i => (a i).map (c.enc (f i))
    change Ok (K.seq.pre f) a ↔ Read Y (fun i => pack (q i))
    constructor
    · intro h
      apply indexed
      · simpa [q] using h.1
      intro Z g j hj hle
      have he : ∀ i, j i < (a (g i)).length := by simpa [q] using hle
      apply ((c.iso (f ∘ₚ g) (fun i => (a (g i))[j i]'(he i))).mp (h.2 g j hj he)).change
      intro i
      simp [q]
      rfl
    · intro h
      apply Ok.seq (K:=K.pre f)
      · simpa [q] using Read.one (a:=q) One.len h
      intro Z g j hj hle
      have he : ∀ i, j i < (q (g i)).length := by simpa [q] using hle
      apply (c.iso (f ∘ₚ g) (fun i => (a (g i))[j i]'(hle i))).mpr
      apply (access (xs:=fun i => q (g i)) (h.pull g) hj he).change
      intro i
      simp [q]
      rfl

end Codec
end ConstrainedForest.PT
