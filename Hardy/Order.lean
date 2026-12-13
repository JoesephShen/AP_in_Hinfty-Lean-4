import Hardy.Reduction
noncomputable section
namespace Hardy
open Filter Topology
open scoped ComplexConjugate

def interval : Vertex → ℝ × ℝ
  | [] => (0,1)
  | false::v => ((interval v).1,(3*(interval v).1+(interval v).2)/4)
  | true::v => (((interval v).1+(interval v).2)/2,((interval v).1+3*(interval v).2)/4)

theorem ordered (v : Vertex) : (interval v).1 < (interval v).2 := by
  induction v with
  | nil => simp [interval]
  | cons b v h => cases b <;> simp only [interval] <;> linarith

/-- Single-coordinate Borel filtration and Fourier half-spaces. The parameter t
is arbitrary. Ties in priority can be broken in any fixed order. -/
structure Coordinates (A : Partition) (t : Vertex → ℝ) where
  Y : SF
  bounded : Bdd Y
  closedY : UniformClosed Y
  prior : ℝ → SF
  thru : ℝ → SF
  pos : Vertex → SF
  cone : ℕ → Bool → SF
  closed : ∀ k, UniformClosed (cone k false)
  weak : ∀ k, cone k true ≤ cone k false
  zero : ∀ k f, f ∈ Y → (∀ x : Sample, x.depth = k → f x = 0) → f ∈ cone k true
  nest : ∀ r s, r < s → thru r ≤ prior s
  inc : ∀ r, prior r ≤ thru r
  inside : ∀ r, thru r ≤ Y
  sub : ∀ v, pos v ≤ thru (t v)
  support : ∀ v k, pos v ≤ cone k true
  mul₁ : ∀ r, Acts (prior r) (prior r) (prior r)
  mul₂ : ∀ r, Acts (thru r) (thru r) (thru r)
  mul₃ : ∀ v, Acts (prior (t v)) (pos v) (pos v)
  mul₄ : ∀ v, Acts (pos v) (pos v) (pos v)
  mulY : Acts Y Y Y
  phase : ∀ v, Partition.phase v ∈ pos v
  bar : ∀ v, (fun x => conj (Partition.phase v x)) ∈ thru (t v)
  arcs : ∀ v, Sees (thru (t v)) (arcAt A v)
  one : ∀ r, (1 : Sample → ℂ) ∈ prior r
  masks : ∀ r n, mask n ∈ thru r
  paste : ∀ r {α : Type} [Fintype α] (b : Sample → α),
    (∀ n, ∃ g, Sees (thru r) g ∧ ∀ x : Sample, x.depth = n → b x = g x) → Sees (thru r) b

abbrev stamp (v : Vertex) := (interval v).2
namespace Coordinates
variable {A : Partition} (C : Coordinates A stamp)
def E : SF where
  carrier := {f | f ∈ C.Y ∧ ∀ k, f ∈ C.cone k false}
  zero_mem' := ⟨C.Y.zero_mem,fun k => (C.cone k false).zero_mem⟩
  add_mem' h g := ⟨C.Y.add_mem h.1 g.1,fun k => (C.cone k false).add_mem (h.2 k) (g.2 k)⟩
  smul_mem' a _ h := ⟨C.Y.smul_mem a h.1,fun k => (C.cone k false).smul_mem a (h.2 k)⟩

def Z : SF where
  carrier := {f | f ∈ C.Y ∧ ∀ᶠ k in atTop, f ∈ C.cone k true}
  zero_mem' := ⟨C.Y.zero_mem,Eventually.of_forall fun k => (C.cone k true).zero_mem⟩
  add_mem' h g := ⟨C.Y.add_mem h.1 g.1,(h.2.and g.2).mono fun k hh =>
    (C.cone k true).add_mem hh.1 hh.2⟩
  smul_mem' a _ h := ⟨C.Y.smul_mem a h.1,h.2.mono fun k hh => (C.cone k true).smul_mem a hh⟩

theorem closedE : UniformClosed C.E := by
  intro f h
  constructor
  · apply C.closedY
    intro ε he
    obtain ⟨g,hg,e⟩ := h ε he
    exact ⟨g,hg.1,e⟩
  · intro k
    apply C.closed k
    intro ε he
    obtain ⟨g,hg,e⟩ := h ε he
    exact ⟨g,hg.2 k,e⟩

theorem cut (n : ℕ) (g : Sample → ℂ) (hg : g ∈ C.Y) : (mask n - 1)*g ∈ C.Z := by
  have h := C.mulY _ (C.Y.sub_mem (C.inside 0 (C.masks 0 n))
    (C.inside 0 (C.inc 0 (C.one 0)))) _ hg
  refine ⟨h,(eventually_gt_atTop n).mono fun k hk => C.zero k _ h ?_⟩
  intro x hx
  simp [mask,hx,hk]

abbrev axes : Axes A where
  Y := C.Y
  E := C.E
  Z := C.Z
  pre v := C.prior (interval v).1
  past v := C.prior (stamp v)
  post v := C.thru (stamp v)
  strict := C.pos
  enter _ := le_rfl
  across v := C.nest _ _ (by simp only [stamp,interval]; linarith [ordered v])
  exit v := C.nest _ _ (by simp only [stamp,interval]; linarith [ordered v])
  start v := (C.inc _).trans (C.nest _ _ (ordered v))
  finish v := C.inc _
  inside v := C.inside _
  bounded := C.bounded
  analytic _ h := h.1
  strictly _ h := h.1
  strictE v _ h := ⟨C.inside _ (C.sub v h),fun k => C.weak k (C.support v k h)⟩
  strictZ v _ h := ⟨C.inside _ (C.sub v h),Eventually.of_forall fun k => C.support v k h⟩
  strictPost := C.sub
  pastMul v := C.mul₁ _
  postMul v := C.mul₂ _
  pastStrict := C.mul₃
  strictMul := C.mul₄
  phase := C.phase
  bar := C.bar
  arcs := C.arcs
  constants := C.one _
  masks v := C.masks _
  pieces v := C.paste _
end Coordinates
end Hardy
