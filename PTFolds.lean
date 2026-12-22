import PTCapacity
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Linear scans. A storage certificate only needs to hold for genuine intermediate prefixes or suffixes of the input. -/
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

variable {xs : ∀ i, List (A i)} {z : ∀ i, B i}

theorem Ok.foldl {f : ∀ i, B i → A i → B i} (c : Codec L)
    {m : X.dom → Nat} (hm : Limited X m)
    (hl : ∀ i s t, xs i = s++t → (c.enc i (s.foldl (f i) (z i))).size ≤ m i)
    (h : Ok K.seq xs) (hz : Ok L z) (hf : Ok (L.arr (K.arr L)) f) :
    Ok L (fun i => (xs i).foldl (f i) (z i)) := by
  let r := fun i j => ((xs i).take j).foldl (f i) (z i)
  have hw : Ok L (fun i => r i (xs i).length) := by
    refine Ok.iterate c r h.length hm (fun i j _ => hl i _ _ (List.take_append_drop j _).symm) hz ?_
    intro Y g j hj he hh
    have hu : Ok (L.pre g) (fun i => f (g i) (r (g i) (j i)) ((xs (g i))[j i]'(he i))) :=
      hf g _ hh (Map.ident _) _ (h.2 g j hj he)
    exact hu.congr fun i => by
      dsimp only [r]
      rw [prefix_step (he i),List.foldl_append]
      rfl
  exact hw.congr fun i => by simp [r]

theorem Ok.foldr {f : ∀ i, A i → B i → B i} (c : Codec L)
    {m : X.dom → Nat} (hm : Limited X m)
    (hl : ∀ i t s, xs i = t++s → (c.enc i (s.foldr (f i) (z i))).size ≤ m i)
    (h : Ok K.seq xs) (hz : Ok L z) (hf : Ok (K.arr (L.arr L)) f) :
    Ok L (fun i => (xs i).foldr (f i) (z i)) := by
  let g := fun i b a => f i a b
  have hg : Ok (L.arr (K.arr L)) g := by
    intro Y u b hb Z v a ha
    have hv : Ok (L.pre u) b := hb
    exact hf (u ∘ₚ v) _ ha (Map.ident _) _ (hv.weaken v)
  have hu := Ok.foldl (f:=g) (z:=z) c hm (xs:=fun i => (xs i).reverse) (by
    intro i s t e
    have he : xs i = t.reverse ++ s.reverse := by simpa using congrArg List.reverse e
    have hh := hl i _ _ he
    rw [List.foldr_reverse] at hh
    exact hh) h.reverse hz @hg
  exact hu.congr fun i => List.foldl_reverse

theorem Fits.foldl {f : ∀ i, B i → A i → B i}
    (b : Fits L) (h : Ok K.seq xs) (hz : Ok L z) (hf : Ok (L.arr (K.arr L)) f) :
    Ok L (fun i => (xs i).foldl (f i) (z i)) := by
  obtain ⟨c,_,hm,hl⟩ := b
  exact Ok.foldl c hm (fun i _ _ _ => hl i _) h hz @hf

theorem Fits.foldr {f : ∀ i, A i → B i → B i}
    (b : Fits L) (h : Ok K.seq xs) (hz : Ok L z) (hf : Ok (K.arr (L.arr L)) f) :
    Ok L (fun i => (xs i).foldr (f i) (z i)) := by
  obtain ⟨c,_,hm,hl⟩ := b
  exact Ok.foldr c hm (fun i _ _ _ => hl i _) h hz @hf
end ConstrainedForest.PT
