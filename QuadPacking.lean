import SimultaneousCuts
/-! Enumerate directed simple four-vertex paths on an eligible set.
Only a fixed fourth power of the vertex list is scanned. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
variable {α : Type} [DecidableEq α] (V : List α) (T : Graph α)
def follows : List α → Bool
  | a::b::L => decide (Adj T a b) && follows (b::L)
  | _ => true

def wordsOf : Nat → List (List α)
  | 0 => [[]]
  | k+1 => V.flatMap (fun v => (wordsOf k).map (fun P => v::P))

def paths4 := (wordsOf V 4).filter (fun P => decide P.Nodup && follows T P)
def packing4 := disjointScan (paths4 V T)

variable {V T} {L : List α} {a b c d : α}
omit [DecidableEq α] in
theorem word_iff {k : Nat} : L ∈ wordsOf V k ↔ L.length=k ∧ InSet V L := by
  induction k generalizing L with
  | zero =>
    cases L <;> simp [wordsOf,InSet]
  | succ k ih =>
    cases L with
    | nil => simp [wordsOf]
    | cons a L =>
      simp only [wordsOf,List.mem_flatMap,List.mem_map,ih,List.cons.injEq,
        List.length_cons,Nat.succ.injEq]
      constructor
      · rintro ⟨x,hx,P,⟨hp,hv⟩,rfl,rfl⟩
        exact ⟨hp,fun _ he => (List.mem_cons.mp he).elim (fun hh => hh.symm ▸ hx) (hv _)⟩
      · rintro ⟨hl,hv⟩
        exact ⟨a,hv _ List.mem_cons_self,L,
          ⟨hl,fun _ hm => hv _ (List.mem_cons_of_mem _ hm)⟩,rfl,rfl⟩

theorem path4_iff : L ∈ paths4 V T ↔
    L.length=4 ∧ Subfamily V L ∧ follows T L = true := by
  simp only [paths4,List.mem_filter,word_iff,Bool.and_eq_true,decide_eq_true_iff]
  exact ⟨fun ⟨⟨hk,hi⟩,hd,he⟩ => ⟨hk,⟨hd,hi⟩,he⟩,
    fun ⟨hk,h,he⟩ => ⟨⟨hk,h.incl⟩,h.unique,he⟩⟩

theorem four_packed (V : List α) (T : Graph α) :
    Packing V (paths4 V T) (packing4 V T) := by
  apply disjoint_spec
  intro L hl
  obtain ⟨hk,hs,_⟩ := path4_iff.mp hl
  refine ⟨hs,?_⟩
  cases L with
  | nil => contradiction
  | cons => exact ⟨_,List.mem_cons_self⟩

theorem follows_four : follows T [a,b,c,d] = true ↔ Adj T a b ∧ Adj T b c ∧ Adj T c d := by
  simp [follows]

omit [DecidableEq α] in
theorem length_four (h : L.length=4) : ∃ a b c d, L=[a,b,c,d] := by
  match L with
  | a::b::R =>
    have h1 : R.length=2 := by simp at h; exact h
    obtain ⟨c,d,rfl⟩ := length_pair h1
    exact ⟨a,b,c,d,rfl⟩
  | [] => contradiction
  | [_] => simp at h
end ConstrainedForest.FG
