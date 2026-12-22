import StoredFlatten
/-! Flatten a list of lists of functions by materializing only the pairs of indices. -/
set_option autoImplicit false
namespace ConstrainedForest.PT
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

structure Position {α : Type} (s : List (List α)) where
  row : Fin s.length
  col : Fin (s.get row).length

namespace Position
variable {α : Type} (s : List (List α))
def enc (p : Position s) := Word.node (.count p.row.val) (.count p.col.val)
def lookup (p : Position s) := (s.get p.row).get p.col
def table := List.ofFn fun r : Fin s.length =>
  List.ofFn (fun c : Fin (s.get r).length => (⟨r,c⟩ : Position s))

theorem recover : (table s).flatten.map (lookup s) = s.flatten := by
  rw [List.map_flatten]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp [table]
  intro i h h'
  rw [List.getElem_map]
  dsimp only [table]
  rw [List.getElem_ofFn]
  apply List.ext_getElem
  · simp
  intro j h1 h2
  rw [List.getElem_map,List.getElem_ofFn]
  rfl

variable (xs : ∀ i, List (List (A i)))
def kind : Kind X (fun i => Position (xs i)) := .data (fun i => enc (xs i))
def code : Codec (kind (X:=X) xs) := Codec.proc _ (by
  intro i a b h
  cases a with | mk r c =>
    cases b with | mk t d =>
      obtain ⟨h1,h2⟩ := Word.node.inj h
      have he : r=t := Fin.ext (Word.count.inj h1)
      subst t
      exact congrArg (fun j => Position.mk r j) (Fin.ext (Word.count.inj h2)))

theorem tables (h : Ok K.seq.seq xs) :
    Ok (kind (X:=X) xs).seq.seq (fun i => table (xs i)) := by
  apply Ok.seq
  · simpa [table] using h.length
  intro Y f j hj he
  have hr : ∀ i, j i < (xs (f i)).length := by simpa [table] using he
  have hx : Ok (K.pre f).seq (fun i => (xs (f i))[j i]'(hr i)) := h.2 f j hj hr
  apply Ok.seq (K:=(kind (X:=X) xs).pre f)
  · simpa [table] using hx.length
  intro Z g q hq hq'
  have hp := Read.pair (hj.pull g) hq
  apply hp.change
  intro i
  change Word.node (.count (j (g i))) (.count (q i)) = enc (xs (f (g i))) _
  unfold table
  simp only [List.getElem_ofFn]
  rfl

theorem decoded (h : Ok K.seq.seq xs) :
    Ok ((kind (X:=X) xs).arr K) (fun i => lookup (xs i)) := by
  apply Ok.lam
  intro Y f p hp
  have he : Read Y (fun i => Word.node (.count (p i).row.val) (.count (p i).col.val)) := hp
  have ht : Ok (K.pre f).seq (fun i => (xs (f i)).get (p i).row) :=
    h.2 f _ he.left (fun i => (p i).row.isLt)
  exact ht.get (j:=fun i => (p i).col.val) he.right (fun i => (p i).col.isLt)
end Position

theorem Ok.flatten {xs : ∀ i, List (List (A i))} (h : Ok K.seq.seq xs) :
    Ok K.seq (fun i => (xs i).flatten) := by
  have hc := (Position.code (X:=X) xs).flatten (Position.tables (X:=X) xs h)
  have hd : Ok ((Position.kind (X:=X) xs).arr K) (fun i => Position.lookup (xs i)) :=
    @Position.decoded X A K xs h
  exact (Ok.map (p:=fun i => Position.lookup (xs i)) hc @hd).congr fun i => Position.recover _

theorem Ok.flatMap {xs : ∀ i, List (A i)} {p : ∀ i, A i → List (B i)} (h : Ok K.seq xs)
    (hp : Ok (K.arr L.seq) p) : Ok L.seq (fun i => (xs i).flatMap (p i)) :=
  (Ok.flatten (Ok.map (p:=p) h @hp)).congr fun _ => by rw [List.flatMap_def]
end ConstrainedForest.PT
