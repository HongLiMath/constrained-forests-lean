import OracleMachine
import Readable
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Sound compilation. A certificate in the bounded recursion calculus yields a single finite, deterministic program for all inputs, oracles and metering degrees. -/
set_option maxHeartbeats 900000
namespace Bill
theorem bundle_out (d : Nat) (x : Word) (n : Bill) (f : Word → Bill)
    {k : Nat} (hn : n.out=.count k) (v : Fin k → Word)
    (hv : ∀ j, (f (.node x (.count j.val))).out = v j) :
    (bundle d x n f).out=pack (List.ofFn v) := by
  simp only [bundle,make]
  rw [hn,Word.asNat]
  apply congrArg pack
  apply List.ext_getElem
  · simp
  intro j hj hk
  have h : j < k := by simpa using hk
  simpa [row,plus] using hv ⟨j,h⟩

theorem scan_out (d : Nat) (x : Word) (b k : Nat) (a : Bill) (f : Word → Bill) (s : Nat → Word)
    (hs : ∀ j, j ≤ k → (s j).size ≤ b) (ha : a.out=s 0)
    (hf : ∀ j : Fin k, (f (.node x (.node (.count j.val) (s j.val)))).out=s (j.val+1)) :
    (scan d x b a f k).out=s k := by
  suffices ∀ j, j ≤ k → (scan d x b a f j).out=s j from this _ (Nat.le_refl _)
  intro j hj
  induction j with
  | zero =>
    change trim b a.out=_
    rw [ha,trim,if_pos (hs _ hj)]
  | succ j ih =>
    simp only [scan,plus,keep,make,ih (Nat.le_of_succ_le hj)]
    have h : (f (.node x (.node (.count j) (s j)))).out=s (j+1) := hf ⟨j,hj⟩
    rw [h,trim,if_pos (hs _ hj)]
end Bill

theorem Read.compile {X : Scope} {z : X.dom → Word} (h : Read X z) :
    ∃ p : Program, Realizes p X z := by
  induction h with
  | input => exact ⟨.input,fun _ _ => rfl⟩
  | const w => exact ⟨.lit w,fun _ _ => rfl⟩
  | sub r hor _ _ a b =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    refine ⟨.comp p q,?_⟩
    intro d i
    simp only [Program.run,Bill.plus,hp d i]
    rw [← hor]
    exact hq d (r i)
  | left _ a =>
    obtain ⟨p,hp⟩ := a
    exact ⟨.left p,fun d i => by simp only [Program.run,Bill.map,Bill.make,hp d i,Word.left]⟩
  | right _ a =>
    obtain ⟨p,hp⟩ := a
    exact ⟨.right p,fun d i => by simp only [Program.run,Bill.map,Bill.make,hp d i,Word.right]⟩
  | pair _ _ a b =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    exact ⟨.pair p q,fun d i => by simp only [Program.run,Bill.join,Bill.make,hp d i,hq d i]⟩
  | one op _ a =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨u,hu⟩ := op.opcode
    exact ⟨.unary u p,fun d i => by simp only [Program.run,Bill.map,Bill.make,hp d i,hu]⟩
  | two op _ _ a b =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    obtain ⟨u,hu⟩ := op.opcode
    exact ⟨.binary u p q,fun d i => by simp only [Program.run,Bill.join,Bill.make,hp d i,hq d i,hu]⟩
  | query _ a =>
    obtain ⟨p,hp⟩ := a
    exact ⟨.query p,fun d i => by simp only [Program.run,Bill.map,Bill.make,hp d i,Word.bits_arr]⟩
  | @test X v z _ _ _ a b c =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    obtain ⟨r,hr⟩ := c
    refine ⟨.branch p q r,?_⟩
    intro d i
    simp only [Program.run,Bill.plus,hp d i,Word.asBool]
    cases he : v i with
    | true => exact hq d ⟨i,he⟩
    | false => exact hr d ⟨i,he⟩
  | @tab X k v _ _ a b =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    refine ⟨.tab p q,?_⟩
    intro d i
    exact Bill.bundle_out d (X.input i) _ (q.run d (X.oracle i)) (hp d i) (v i)
      (fun j => hq d ⟨i,j⟩)
  | @loop X k b s _ _ hs _ _ a u c e =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := u
    obtain ⟨r,hr⟩ := c
    obtain ⟨f,hf⟩ := e
    refine ⟨.loop p q r f,?_⟩
    intro d i
    simp only [Program.run,Bill.repeatBounded,Bill.plus,hp d i,hq d i,Word.asNat]
    exact Bill.scan_out d _ _ _ _ _ (s i) (hs i) (hr d i) (fun j => hf d ⟨i,j⟩)

#print axioms Read.compile
end ConstrainedForest.PT
