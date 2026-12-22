import PTScanSums
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! A left-to-right refinement computes the same interval subdivision as the recursive splitting formula. The list stays linear even with repeated or unsorted cuts. -/
open Piecewise

abbrev Seg := Rat × Rat
def bisect (s : List Seg) (u : Rat) :=
  s.flatMap fun z => if z.1 < u ∧ u < z.2 then [(z.1,u),(u,z.2)] else [z]

pt_derive bisect

theorem distribute (l r : List Seg) (xs : List Rat) :
    xs.foldl bisect (l++r) = xs.foldl bisect l ++ xs.foldl bisect r := by
  induction xs generalizing l r with
  | nil => rfl
  | cons a xs ih =>
    have e : bisect (l++r) a = bisect l a ++ bisect r a := List.flatMap_append
    rw [List.foldl_cons,e,ih,List.foldl_cons,List.foldl_cons]

def segments (s t : Rat) (xs : List Rat) := xs.foldl bisect [(s,t)]

theorem segments_cons (s t a : Rat) (xs : List Rat) :
    segments s t (a::xs) = if s < a ∧ a < t then segments s a xs ++ segments a t xs
      else segments s t xs := by
  unfold segments
  rw [List.foldl_cons]
  by_cases h : s < a ∧ a < t
  · rw [if_pos h]
    have he : bisect [(s,t)] a = [(s,a)] ++ [(a,t)] := by simp [bisect,h]
    rw [he,distribute]
  · rw [if_neg h]
    simp [bisect,h]

theorem exactPieces (s t : Rat) (xs : List Rat) :
    (segments s t xs).map (fun z => Leg.mk z.1 z.2 (z.2-z.1)) = divide s t xs := by
  induction xs generalizing s t with
  | nil => rfl
  | cons a xs ih =>
    rw [segments_cons,divide]
    split
    · rw [List.map_append,ih,ih]
    · exact ih _ _

theorem exactMesh (s t : Rat) (xs : List Rat) :
    (segments s t xs).filterMap (fun z => if z.1 < z.2 then
      some (Slice.mk ((z.1+z.2)/2) (z.2-z.1)) else none) = mesh s t xs := by
  induction xs generalizing s t with
  | nil =>
    rw [mesh]
    change List.filterMap _ [(s,t)] = _
    by_cases h : s < t <;> simp [h]
  | cons a xs ih =>
    rw [segments_cons,mesh]
    split
    · rw [List.filterMap_append,ih,ih]
    · exact ih _ _

theorem segment_count (s t : Rat) (xs : List Rat) : (segments s t xs).length ≤ 1+xs.length := by
  by_cases h : s ≤ t
  · have he := linear_count h xs
    rwa [← exactPieces,List.length_map] at he
  induction xs with
  | nil => simp [segments]
  | cons a xs ih =>
    have he : ¬(s < a ∧ a < t) := fun g => h (Rat.le_trans (Rat.le_of_lt g.1) (Rat.le_of_lt g.2))
    rw [segments_cons,if_neg he,List.length_cons]
    omega

theorem segment_bounds {S : List Rat} {s t : Rat} (xs : List Rat)
    (hs : s ∈ S) (ht : t ∈ S) (hx : ∀ x ∈ xs, x ∈ S) :
    ∀ z ∈ segments s t xs, z.1 ∈ S ∧ z.2 ∈ S := by
  induction xs generalizing s t with
  | nil => simpa [segments] using And.intro hs ht
  | cons a xs ih =>
    have ha := hx a (by simp)
    have hv := fun x (h : x ∈ xs) => hx x (List.mem_cons_of_mem _ h)
    rw [segments_cons]
    split
    · intro z hz
      exact (List.mem_append.mp hz).elim (ih hs ha hv z) (ih ha ht hv z)
    exact ih hs ht hv

theorem Rules.ConstrainedForest.PT.segments (X : Scope) (s : X.dom → Rat) (hs : Ok (kRat X) s)
    (t : X.dom → Rat) (ht : Ok (kRat X) t) (xs : X.dom → List Rat) (h : Ok (kRat X).seq xs) :
    Ok ((kRat X).pair (kRat X)).seq (fun i => segments (s i) (t i) (xs i)) := by
  let L := ((kRat X).pair (kRat X)).seq
  let S := fun i => s i :: t i :: xs i
  have hv : Ok (kRat X).seq S := Ok.cons hs (Ok.cons ht h)
  let c := Codec.rat X
  have hm := Limited.size c.seq hv
  have hn := (Limited.const X 1).add (.of_read h.length)
  have hb := (hn.mul (((hm.add hm).add (.const X 1)).add (.const X 1))).add (.const X 1)
  have hu : Ok (L.arr ((kRat X).arr L)) (fun _ => _root_.ConstrainedForest.PT.bisect) := by
    intro Y f a ha Z g t ht
    have hw : Ok (L.pre f) a := ha
    exact Rules.ConstrainedForest.PT.bisect Z _ (hw.weaken g) _ ht
  refine Ok.foldl (f:=fun _ => _root_.ConstrainedForest.PT.bisect)
    (c.pair c).seq hb ?_ h (Ok.cons (Ok.mk hs ht) (Ok.nil _)) @hu
  intro i u v e
  have he : ( _root_.ConstrainedForest.PT.segments (s i) (t i) u).length ≤ 1+(xs i).length :=
    Nat.le_trans (segment_count _ _ _) (by rw [e,List.length_append]; omega)
  refine Nat.le_trans (arr_le _ _ _ ?_) (Nat.add_le_add_right (Nat.mul_le_mul_right _ he) _)
  intro z hz
  have h0 : ∀ x ∈ u, x ∈ S i := by simp only [S,e,List.mem_cons,List.mem_append]; grind
  obtain ⟨h1,h2⟩ := segment_bounds (s:=s i) (t:=t i) u (by simp [S]) (by simp [S]) h0 z hz
  exact Nat.add_le_add_right (Nat.add_le_add (le_arr Word.frac h1) (le_arr Word.frac h2)) _

pt_via Piecewise.divide using exactPieces
pt_via mesh using exactMesh
end ConstrainedForest.PT
