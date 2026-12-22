import InsideSlot
/-! Index child prefixes by their length. At odd indices one may
use either member of the next pair, without losing nesting. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α : Type} {V U L R : List α} {W : List (List α)} {i j : Nat}

theorem take_left (L R : List α) : (L++R).take L.length = L := by
  rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length]
theorem take_incl (V : List α) (h : i ≤ j) : InSet (V.take j) (V.take i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add]
  exact fun _ ha => List.mem_append.mpr (.inl ha)
theorem split_after (h : i < V.length) : ∃ L a R, V=L++a::R ∧ L.length=i := by
  have hh := List.take_append_drop i V
  have ht : (V.take i).length=i := by rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt h)]
  cases he : V.drop i with
  | nil =>
    rw [he,List.append_nil] at hh
    have := congrArg List.length hh
    omega
  | cons a R =>
    rw [he] at hh
    exact ⟨_,a,R,hh.symm,ht⟩

theorem flat_incl {L R : List (List α)} (h : InSet R L) : InSet R.flatten L.flatten := by
  intro i hi
  obtain ⟨P,hp,ha⟩ := List.mem_flatten.mp hi
  exact List.mem_flatten.mpr ⟨P,h _ hp,ha⟩

theorem flat_length_of {k : Nat} (h : ∀ P ∈ W, P.length=k) :
    W.flatten.length = k*W.length := by
  induction W with
  | nil => simp
  | cons P W ih =>
    rw [List.flatten_cons,List.length_append,h _ List.mem_cons_self,
      ih (fun _ hp => h _ (List.mem_cons_of_mem _ hp)),List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem odd_nodup {a : α} (hd : (L++U++R).Nodup) (ha : a ∈ U) : (L++[a]).Nodup := by
  obtain ⟨hh,_,_⟩ := List.nodup_append.mp hd
  obtain ⟨ht,_,he⟩ := List.nodup_append.mp hh
  exact List.nodup_append.mpr ⟨ht,by simp,fun x hx y hy =>
    by rw [List.mem_singleton.mp hy]; exact he _ hx _ ha⟩

def pairedTake (select : List α → List α → α) (W : List (List α)) (i : Nat) :=
  let L := (W.take (i/2)).flatten
  if i%2=0 then L else L++[select L ((W.drop (i/2)).headD [])]

theorem paired_even (f : List α → List α → α) (W : List (List α)) (i : Nat) :
    pairedTake f W (2*i) = (W.take i).flatten := by
  simp [pairedTake]
theorem paired_odd (f : List α → List α → α) (W R : List (List α)) (P : List α) :
    pairedTake f (W++P::R) (2*W.length+1) = W.flatten ++ [f W.flatten P] := by
  rw [pairedTake,show (2*W.length+1)/2=W.length by omega,
    show (2*W.length+1)%2=1 by omega]
  simp only [take_left,List.drop_left,List.headD_cons,show ¬ (1:Nat)=0 by decide,↓reduceIte]
end ConstrainedForest
