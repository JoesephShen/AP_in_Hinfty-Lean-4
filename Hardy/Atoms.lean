import Hardy.Source

noncomputable section
namespace Hardy
open Filter Topology
variable {X Q Ω σ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    {R : Representation X} {L : RawLevels Q Ω σ} {P : Pairings L} {a : ℕ → ℕ}

def productTest (W : WindowTest R) (k : ℕ) (f g : Hinf) :=
  W.weight k (fun z => f.val z * g.val z)

/-- Normalized elementary tensors. For each of the two analytic images
there is a local polynomial model with vanishing orbit error. -/
structure Atoms (R : Representation X) (L : RawLevels Q Ω σ) (P : Pairings L)
    (a : ℕ → ℕ) where
  W : WindowTest R
  lift : L.reps →ₗ[ℂ] (Tests X → Hinf)
  contract : ∀ u (r : ℝ), 0 ≤ r → (∀ w, ‖u.val w‖ ≤ r) → ∀ i, ‖lift u i‖ ≤ r
  row : L.reps → Tests X → Ω → ℂ
  evaluate : ∀ u i w, i ∈ perp (orbitIdeal W.x) →
    ∃ j, row u i w = L.slice j (L.proj u)
  row_bound : ∀ u i (r : ℝ), 0 ≤ r → (∀ w, ‖row u i w‖ ≤ r) → ‖lift u i‖ ≤ r
  positive : Set (↥L.reps)
  sub : positive ⊆ P.atoms
  denseZ : ∀ u, L.proj u = 0 → ∀ ε : ℝ, 0 < ε → ∃ v ∈ Submodule.span ℂ positive,
    ∀ w, ‖u.val w-v.val w‖ ≤ ε
  pure : ∀ u ∈ P.atoms, ∃ (f g : Hinf) (b c : ℕ → Hinf),
    lift u = (fun i => evaluation (R.s g) i • f) ∧ ‖g‖ ≤ 1 ∧ (∀ k, ‖b k‖ ≤ 1) ∧
    Tendsto (fun k => R.s (f-b k) (W.x k)) atTop (𝓝 0) ∧
    Tendsto (fun k => R.s (g-c k) (W.x k)) atTop (𝓝 0) ∧
    (u ∈ positive → ∀ᶠ k in atTop, R.s (c k) (W.x k) = 0) ∧
    ∀ k, productTest W k (b k) (c k) = P.q k (a k) u
  mult : ∀ f g : Hinf, R.s (R.p (R.s f * R.s g)) = R.s f * R.s g

namespace Atoms
variable (D : Atoms R L P a)

theorem lift_closure (A : Set (↥L.reps)) (V : Submodule ℂ (Tests X → ℂ))
    (h : ∀ u ∈ A, D.lift u ∈ elementary Hinf V)
    (u : L.reps) (dense : ∀ ε : ℝ, 0 < ε → ∃ v ∈ Submodule.span ℂ A,
      ∀ w, ‖u.val w-v.val w‖ ≤ ε) : D.lift u ∈ uclose (elementary Hinf V) := by
  intro ε he
  obtain ⟨v,hv,hh⟩ := dense _ (half_pos he)
  have hl : Submodule.span ℂ A ≤ (elementary Hinf V).comap D.lift :=
    Submodule.span_le.mpr (fun x hx => h _ hx)
  refine ⟨D.lift v,hl hv,fun i => ?_⟩
  have hb := D.contract (u-v) _ (half_pos he).le hh i
  rw [map_sub,Pi.sub_apply,norm_sub_rev] at hb
  exact lt_of_le_of_lt hb (half_lt_self he)

theorem lift_positive (u : L.reps) (hu : u ∈ D.positive) :
    D.lift u ∈ elementary Hinf ((orbitIdeal D.W.x).map evaluation) := by
  obtain ⟨f,g,b,c,h,_,_,_,hc,hz,_⟩ := D.pure u (D.sub hu)
  have hg : R.s g ∈ orbitIdeal D.W.x := by
    refine hc.congr' ?_
    filter_upwards [hz hu] with k hk
    rw [map_sub,ContinuousLinearMap.sub_apply,hk,sub_zero]
  exact Submodule.subset_span ⟨f,_,⟨R.s g,hg,rfl⟩,h⟩

theorem product_bound (k : ℕ) (f g : Hinf) (hf : ‖f‖ ≤ 1) :
    ‖productTest D.W k f g‖ ≤ ‖R.s g (D.W.x k)‖ := by
  have e : productTest D.W k f g = D.W.weight k
      (fun z => (R.p (R.s f * R.s g)).val z) := by
    simp only [productTest,R.product,R.left]
  rw [e]
  apply le_trans (D.W.probe k _)
  rw [D.mult,ContinuousLinearMap.mul_apply]
  exact ((R.s f).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) ((R.shortS f).trans hf))

theorem compare_one (u : L.reps) (hu : u ∈ P.atoms) :
    Tendsto (fun k => D.W.test k (fun i => R.s (D.lift u i)) - P.q k (a k) u)
      atTop (𝓝 0) := by
  obtain ⟨f,g,b,c,h,hg,hb,hl,hr,_,he⟩ := D.pure u hu
  have eq (k : ℕ) : D.W.test k (fun i => R.s (D.lift u i)) - P.q k (a k) u =
      productTest D.W k g (f-b k) + productTest D.W k (b k) (g-c k) := by
    rw [h,← he k]
    simp only [map_smul,WindowTest.test,LinearMap.comp_apply,on_simple,R.product,R.left,
      productTest,← map_add,← map_sub]
    congr 1
    funext z
    simp
    <;> ring
  simp_rw [eq]
  have h1 := squeeze_zero_norm (fun k => D.product_bound k g (f-b k) hg)
    (by simpa using hl.norm)
  have h2 := squeeze_zero_norm (fun k => D.product_bound k (b k) (g-c k) (hb k))
    (by simpa using hr.norm)
  simpa using h1.add h2

theorem compare_span (u : L.reps) (hu : u ∈ Submodule.span ℂ P.atoms) :
    Tendsto (fun k => D.W.test k (fun i => R.s (D.lift u i)) - P.q k (a k) u)
      atTop (𝓝 0) := by
  induction hu using Submodule.span_induction with
  | mem f h => exact D.compare_one f h
  | zero =>
    simp only [map_zero,Pi.zero_apply]
    change Tendsto (fun k => D.W.test k 0 - 0) atTop (𝓝 0)
    simp
  | add x y _ _ hx hy =>
    simpa only [map_add,Pi.add_apply,← Pi.add_def,add_sub_add_comm,add_zero] using hx.add hy
  | smul c x _ hx =>
    simpa only [map_smul,Pi.smul_apply,← Pi.smul_def,smul_sub,smul_zero] using hx.const_smul c

def transport : Transport R L P.data a where
  W := D.W
  lift := D.lift
  belongs u := by
    apply D.lift_closure P.atoms _ _ u (P.dense u)
    intro v hv
    obtain ⟨f,g,_,_,h,_⟩ := D.pure v hv
    exact Submodule.subset_span ⟨f,_,⟨R.s g,rfl⟩,h⟩
  contract := D.contract
  congr u v h := by
    rw [← map_sub]
    exact D.lift_closure D.positive _ D.lift_positive _ (D.denseZ (u-v)
      (by rw [P.proj_sub,h,sub_self]))
  row := D.row
  evaluate := D.evaluate
  row_bound := D.row_bound
  finiteR := ↑(Submodule.span ℂ P.atoms)
  denseR := P.dense
  restriction u v r hr h k := by
    have hh := P.shortQ k (a k) (u-v) r hr h
    rw [map_sub,← dist_eq_norm] at hh
    exact hh
  comparison := D.compare_span
end Atoms

theorem main_reduction [CompleteSpace X] [Nontrivial X] [CompleteSpace Q]
    (M : TaylorModel X) (L : RawLevels Q Ω σ) (P : Pairings L)
    (D : ∀ a, Atoms M.R L P a) :
    (∃ (a : ℕ → ℕ) (F : Tests X → Op X), Cycle (boundaries (D a).W.x) F ∧
      UnitDistance (boundaries (D a).W.x) F ∧
      NonzeroKernel (boundaries (D a).W.x) (ambientT X)) ∧
    ¬ AP Hinf ∧ ¬ AP (Op X) ∧ ¬ UAP DiscAlgebra :=
  announcement M L P.data (fun a => (D a).transport)
end Hardy
