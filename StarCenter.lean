import FarEnd
/-! Distances to a point of a copy interval. A star bound at both
physical endpoints implies the same bound at every interior point. -/
set_option autoImplicit false
namespace ConstrainedForest.Kruskal
def along (L t a b : Rat) := least (t+a) (L-t+b)
theorem triple_along {L t a b c x y z p : Rat} (ht : 0 ≤ t) (hu : t ≤ L)
    (h1 : p ≤ a+b+c) (h2 : p ≤ x+y+z)
    (ha : a ≤ L+x ∧ x ≤ L+a) (hb : b ≤ L+y ∧ y ≤ L+b) (hc : c ≤ L+z ∧ z ≤ L+c) :
    p ≤ along L t a x + along L t b y + along L t c z := by
  unfold along least
  split <;> split <;> split <;> grind

theorem along_bound {L t a b x y p : Rat} (ht : 0 ≤ t) (hu : t ≤ L)
    (h1 : p ≤ a+b) (h2 : p ≤ x+y) (ha : a ≤ L+x) (hb : b ≤ L+y) :
    p ≤ along L t a x + along L t b y := by
  unfold along least
  split <;> split <;> grind

variable {n : Nat}
structure Profile (P : BSet (Fin n)) (d : Table n) (f : Fin n → Rat) : Prop where
  pos : ∀ a, P a = true → 0 ≤ f a
  path : ∀ {a b}, P a = true → P b = true → d a b ≤ f a+f b
  star : ∀ {a b c}, P a = true → P b = true → P c = true →
    (1-gammaCF)*tripleDrop P d a b c ≤ f a+f b+f c

def OnInterval (f g : Fin n → Rat) (L t : Rat) := fun a => along L t (f a) (g a)
theorem Profile.interval {P : BSet (Fin n)} {d : Table n} {f g : Fin n → Rat}
    (hf : Profile P d f) (hg : Profile P d g) {L t : Rat} (ht : 0 ≤ t) (hu : t ≤ L)
    (hh : ∀ a, P a = true → f a ≤ L+g a ∧ g a ≤ L+f a) :
    Profile P d (OnInterval f g L t) := by
  constructor
  · intro a ha
    have := hf.pos a ha
    have := hg.pos a ha
    exact least_bound (by grind) (by grind)
  · intro a b ha hb
    exact along_bound ht hu (hf.path ha hb) (hg.path ha hb) (hh _ ha).1 (hh _ hb).1
  · intro a b c ha hb hc
    exact triple_along ht hu (hf.star ha hb hc) (hg.star ha hb hc) (hh _ ha) (hh _ hb) (hh _ hc)

def depth (P : BSet (Fin n)) (f : Fin n → Rat) : Rat :=
  ((argmin f ((List.finRange n).filter P)).map f).getD 0

theorem nearest {P : BSet (Fin n)} (hn : ∃ a, P a = true) (f : Fin n → Rat) :
    ∃ a, P a = true ∧ depth P f = f a ∧ ∀ b, P b = true → depth P f ≤ f b := by
  obtain ⟨b,hb⟩ := hn
  obtain ⟨a,ha⟩ := argmin_exists (w:=f) (xs:=(List.finRange n).filter P)
    ⟨b,List.mem_filter.mpr ⟨mem_all b,hb⟩⟩
  obtain ⟨hi,hl⟩ := argmin_spec ha
  unfold depth
  rw [ha]
  exact ⟨a,(List.mem_filter.mp hi).2,rfl,fun c hc => hl c (List.mem_filter.mpr ⟨mem_all _,hc⟩)⟩

theorem depth_le {P : BSet (Fin n)} {a : Fin n} (f : Fin n → Rat) (ha : P a = true) :
    depth P f ≤ f a := by
  obtain ⟨_,_,_,h⟩ := nearest ⟨a,ha⟩ f
  exact h _ ha

theorem depth_pos {P : BSet (Fin n)} {d : Table n} {f : Fin n → Rat} (hf : Profile P d f)
    (hn : ∃ a, P a = true) : 0 ≤ depth P f := by
  obtain ⟨a,ha,he,_⟩ := nearest hn f
  rw [he]; exact hf.pos _ ha

def Close (P : BSet (Fin n)) (f g : Fin n → Rat) (l : Rat) : Prop :=
  ∀ a, P a = true → f a ≤ l + g a ∧ g a ≤ l + f a

theorem Close.symm {P : BSet (Fin n)} {f g : Fin n → Rat} {l : Rat} (h : Close P f g l) :
    Close P g f l := fun a ha => (h a ha).symm
theorem Close.shift {P : BSet (Fin n)} {f g : Fin n → Rat} {l : Rat} (h : Close P f g l)
    (hn : ∃ a, P a = true) : depth P f ≤ l + depth P g := by
  obtain ⟨a,ha,he,_⟩ := nearest hn g
  rw [he]
  exact Rat.le_trans (depth_le _ ha) (h _ ha).1

end ConstrainedForest.Kruskal
