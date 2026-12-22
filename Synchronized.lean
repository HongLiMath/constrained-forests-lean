import InverseSample
/-! A single auxiliary uniform coordinate supplies all requested
one-coordinate marginals. No product enumeration is needed. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
variable {α β : Type} (xs : List α) (μ : α → Law β) (z : β)
def breaks := xs.flatMap fun x => marks 0 (μ x)
def simultaneous : Law (α → β) :=
  (mesh 0 1 (breaks xs μ)).map fun d => ⟨d.width,fun x => draw z d.x 0 (μ x)⟩
def realize : Law (List β) := (simultaneous xs μ z).push (fun r => xs.map r)

theorem valid_simultaneous : (simultaneous xs μ z).Valid := by
  have hd := mesh_spec (a:=0) (b:=1) (by decide +kernel) (breaks xs μ)
  constructor
  · intro i hi
    obtain ⟨d,hd',rfl⟩ := List.mem_map.mp hi
    exact (hd.valid d hd').1
  · rw [total,simultaneous,rs_map]
    change extent _ = 1
    rw [hd.length]
    decide +kernel

theorem valid_realize : (realize xs μ z).Valid := (valid_simultaneous xs μ z).push _

theorem size_realize :
    (realize xs μ z).length ≤ (xs.flatMap μ).length + 1 := by
  have hb : (breaks xs μ).length = (xs.flatMap μ).length := by
    unfold breaks
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons,List.length_append,marks_size,ih]
  rw [realize,push,List.length_map,simultaneous,List.length_map,← hb]
  exact mesh_size 0 1 _

variable {xs μ z}
theorem Valid.sample {m : Law β} (h : m.Valid) {u : Rat} (hu : 0 < u) (hv : u < 1)
    (z : β) : ∃ i ∈ m, draw z u 0 m = i.val ∧ ∀ f, step f 0 m u = f i.val :=
  draw_member h.pos (Rat.le_of_lt hu) (by rw [Rat.zero_add,h.unit]; exact hv) z

theorem realize_support {t : Outcome (List β)} (hv : ∀ x ∈ xs, (μ x).Valid)
    (ht : t ∈ realize xs μ z) :
    ∃ r : α → β, t.val = xs.map r ∧ ∀ x ∈ xs, ∃ i ∈ μ x, r x = i.val := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hi
  have hs := (mesh_spec (a:=0) (b:=1) (by decide +kernel) (breaks xs μ)).valid _ hd
  refine ⟨fun x => draw z d.x 0 (μ x),rfl,?_⟩
  intro x hx
  obtain ⟨j,hj,he,_⟩ := (hv x hx).sample hs.2.1 hs.2.2 z
  exact ⟨j,hj,he⟩

theorem marginal {x : α} (hx : x ∈ xs) (hv : (μ x).Valid) (z : β) (f : β → Rat) :
    (simultaneous xs μ z).mean (fun r => f (r x)) = (μ x).mean f := by
  have hd := mesh_spec (a:=0) (b:=1) (by decide +kernel) (breaks xs μ)
  have hc : InSet (breaks xs μ) (marks 0 (μ x)) :=
    fun _ hi => List.mem_flatMap.mpr ⟨x,hx,hi⟩
  rw [mean,simultaneous,rs_map,← integrate_step hd hv.pos Rat.le_refl
    (by rw [Rat.zero_add,hv.unit]; exact Rat.le_refl) (hd.zero Rat.le_refl) hc f]
  apply rs_congr
  intro d hd'
  have hs := hd.valid _ hd'
  obtain ⟨i,_,he,hf⟩ := hv.sample hs.2.1 hs.2.2 z
  dsimp only
  rw [he,hf]

theorem mean_realize (hv : ∀ x ∈ xs, (μ x).Valid) (z : β) (f : β → Rat) :
    (realize xs μ z).mean (fun t => rs t f) = rs xs (fun x => (μ x).mean f) := by
  simp only [realize,mean_push,rs_map]
  rw [mean_sum (simultaneous xs μ z) xs (fun r x => f (r x))]
  exact rs_congr fun _ hx => marginal hx (hv _ hx) z f
end ConstrainedForest.Law
