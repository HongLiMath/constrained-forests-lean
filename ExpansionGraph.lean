import Quotient
/-! Replacing a contracted zero set using exactly the ports requested
by the outer solution. A forest certificate is obtained by subsequent pruning. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

def inner (U : I.Cut) (e : Fin I.m) : Bool := U (I.left e) && U (I.right e)
def outer (U : I.Cut) (F : I.Edges) : I.Edges := diff F (I.inner U)
def port (U : I.Cut) (e : Fin I.m) : Fin I.n :=
  if U (I.left e) then I.left e else I.right e
def requested (U : I.Cut) (F : I.Edges) (e : Fin I.m) : Prop :=
  F e = true ∧ I.cutBit U e = true

def connects (U : I.Cut) (F J : I.Edges) : Prop :=
  ∀ e d, I.requested U F e → I.requested U F d →
    (I.components J).cell (I.port U e) (I.port U d) = true

theorem port_mem {U : I.Cut} {F : I.Edges} {e : Fin I.m}
    (he : I.requested U F e) : U (I.port U e) = true := by
  have hh := he.2
  unfold port
  cases h : U (I.left e) <;> cases k : U (I.right e) <;> simp [cutBit,h,k] at hh ⊢

theorem few_ports {U : I.Cut} {F : I.Edges}
    (h : ∀ e d, I.requested U F e → I.requested U F d → e = d)
    (J : I.Edges) : I.connects U F J := by
  intro e d h₁ h₂
  rw [h e d h₁ h₂]
  exact (I.components J).refl _

theorem miss_union {F J : I.Edges} {S : I.Cut} :
    I.misses (cup F J) S ↔ I.misses F S ∧ I.misses J S := by
  constructor
  · intro h
    exact ⟨fun e he => h e (by simp [cup,he]), fun e he => h e (by simp [cup,he])⟩
  · rintro ⟨h,k⟩ e he
    rcases (Bool.or_eq_true _ _).mp he with hx | hx
    · exact h e hx
    · exact k e hx

theorem port_monochrome {U S : I.Cut} {F J : I.Edges} (hc : I.connects U F J)
    (hs : I.misses J S) :
    ∃ col : Bool, ∀ e, I.requested U F e → S (I.port U e) = col := by
  by_cases h : ∃ d, I.requested U F d
  · obtain ⟨d,hd⟩ := h
    exact ⟨S (I.port U d),fun e he =>
      (I.components_spec J S).mpr hs _ _ (hc e d he hd)⟩
  · exact ⟨false,fun e he => False.elim (h ⟨e,he⟩)⟩

def fill (U S : I.Cut) (col : Bool) : I.Cut := fun v => if U v then col else S v

theorem fill_value {U S : I.Cut} (hz : I.f U = false) (hs : I.f (cap U S) = false)
    (col : Bool) : I.f (I.fill U S col) = I.f S := by
  have hsub : sub (cap U S) S := by intro v h; simp [cap] at h; exact h.2
  have he : diff S (cap U S) = diff S U := by
    funext v
    cases h : S v <;> simp [diff,cap,h]
  have hh := I.proper.remove hs hsub
  rw [he] at hh
  cases col with
  | false =>
    have h : I.fill U S false = diff S U := by
      funext v; cases h : U v <;> simp [fill,diff,h]
    rw [h,hh]
  | true =>
    have h : I.fill U S true = cup U (diff S U) := by
      funext v; cases h : U v <;> simp [fill,cup,diff,h]
    have hd : disj U (diff S U) := fun v hv => by simp [diff,hv]
    rw [h,I.proper.add hz hd,hh]

theorem fill_missed {U S : I.Cut} {F : I.Edges} {a : Fin I.n} (ha : U a = true)
    (h : I.misses (I.outer U F) S) {col : Bool}
    (portc : ∀ e, I.requested U F e → S (I.port U e) = col)
    (c : I.Point) (hc : ∀ e, 0 ≤ c e) :
    (I.quotient (I.squash U a) c hc).misses F (I.fill U S col) := by
  intro e he
  have paid : I.inner U e = false → S (I.left e) = S (I.right e) := by
    intro hi
    exact h e (by simp [outer,diff,hi,he])
  have attach : I.cutBit U e = true → S (I.port U e) = col :=
    fun hs => portc e ⟨he,hs⟩
  change I.fill U S col (I.squash U a (I.left e)) =
    I.fill U S col (I.squash U a (I.right e))
  cases hl : U (I.left e) <;> cases hr : U (I.right e) <;>
    simp [inner,cutBit,port,fill,squash,hl,hr,ha] at paid attach ⊢ <;> grind

/-- No hidden hypothesis that the outer solution is a tree, or that
its attachment points are distinct. -/
theorem expand_feasible {U : I.Cut} {a : Fin I.n} (ha : U a = true)
    (hz : I.f U = false) (c : I.Point) (hc : ∀ e, 0 ≤ c e)
    {F J : I.Edges} (hf : (I.quotient (I.squash U a) c hc).feasible F)
    (hj : (I.restricted U hz).feasible J) (conn : I.connects U F J) :
    I.feasible (cup (I.outer U F) J) := by
  rw [I.feasible_cuts]
  intro S hs
  obtain ⟨h₁,h₂⟩ := I.miss_union.mp hs
  have hint := I.restricted_feasible.mp hj S h₂
  obtain ⟨col,hp⟩ := I.port_monochrome conn h₂
  have he := I.fill_missed ha h₁ hp c hc
  have hout := ((I.quotient (I.squash U a) c hc).feasible_cuts F).mp hf _ he
  change I.f (I.pull (I.squash U a) (I.fill U S col)) = false at hout
  rw [I.pulled_side U _ a (fun v hv => by simp [fill,hv,ha]),
      I.fill_value hz hint] at hout
  exact hout

/-- Splitting and recombining internal subproblems on a partition. -/
theorem repeat_feasible {D : Blocks (Fin I.n)} {F : I.Edges}
    (h : ∀ v S, I.misses F S → I.f (cap (D.cell v) S) = false) :
    I.feasible F := by
  rw [I.feasible_cuts]
  intro S hs
  let E : Blocks (Fin I.n) :=
    { cell := fun v w => D.cell v w && (S v == S w)
      refl := by intro v; simp [D.refl]
      congr := by
        intro v w hw
        simp at hw
        rw [D.congr v w hw.1,hw.2] }
  have hst : E.stable S := by
    intro v w he
    simp [E] at he
    exact he.2
  apply E.zero_of_classes I.proper (List.finRange I.n) S hst (fun v _ => mem_all v)
  intro v hv
  have he : E.cell v = cap (D.cell v) S := by
    funext w
    simp [E,cap,hv]
  rw [he]
  exact h v S hs
end ConstrainedForest.Instance
