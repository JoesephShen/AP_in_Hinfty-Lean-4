import Hardy.Tensor

noncomputable section
namespace Hardy
open Filter Topology
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable (R : Representation X)

def pointTest (z : disc) : Tests X := by
  let e : Op X →ₗ[ℂ] ℂ := {
    toFun := fun U => (R.p U).val z
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  have h (U : Op X) : ‖e U‖ ≤ 1 * ‖U‖ := by
    rw [one_mul]
    exact ((R.p U).val.norm_coe_le_norm z).trans (R.shortP U)
  exact ⟨e.mkContinuous 1 h,e.mkContinuous_norm_le zero_le_one h⟩

def symbolDiagonal : (Tests X → Op X) →ₗ[ℂ] (disc → ℂ) where
  toFun F z := (pointTest R z).val (F (pointTest R z))
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp

theorem on_simple (T U : Op X) :
    symbolDiagonal R (fun i => evaluation U i • T) = fun z => (R.p (T*U)).val z := by
  funext z
  rw [R.product]
  change (pointTest R z).val ((pointTest R z).val U • T) = _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

/-- A norm-one extension of the Taylor functional to bounded functions,
further extended algebraically to all functions. All estimates are on
bounded inputs. The last condition is the core probe estimate at g=1. -/
structure WindowTest (R : Representation X) where
  x : ℕ → X
  unit : ∀ k, ‖x k‖ = 1
  weak : ∀ f : DualX X, Tendsto (fun k => f (x k)) atTop (𝓝 0)
  weight : ℕ → (disc → ℂ) →ₗ[ℂ] ℂ
  bound : ∀ k f (r : ℝ), 0 ≤ r → (∀ z, ‖f z‖ ≤ r) → ‖weight k f‖ ≤ r
  probe : ∀ k (f : Hinf), ‖weight k (fun z => f.val z)‖ ≤ ‖R.s f (x k)‖

/-- Textbook compactness criterion for weakly null sequences. -/
axiom compact_weak (U : Op X) (x : ℕ → X) (h : compactBall U)
    (hu : ∀ n, ‖x n‖ = 1)
    (hw : ∀ f : DualX X, Tendsto (fun n => f (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => U (x n)) atTop (𝓝 0)

namespace WindowTest
variable {R} (W : WindowTest R)

def test (k : ℕ) := (W.weight k).comp (symbolDiagonal R)

theorem contractive (k : ℕ) (F : Tests X → Op X) (r : ℝ) (hr : 0 ≤ r)
    (hf : ∀ i, ‖F i‖ ≤ r) : ‖W.test k F‖ ≤ r := by
  apply W.bound _ _ _ hr
  intro z
  let i := pointTest R z
  exact (i.val.le_opNorm (F i)).trans ((mul_le_of_le_one_left
    (norm_nonneg _) i.property).trans (hf i))

theorem left_ideal {U : Op X} (hu : U ∈ orbitIdeal W.x) (T : Op X) :
    T * U ∈ orbitIdeal W.x := by
  change Tendsto (fun n => U (W.x n)) atTop (𝓝 0) at hu
  have hh := (T.continuous.tendsto 0).comp hu
  rw [map_zero] at hh
  exact hh

theorem kills_rank_one (hk : ∀ U, R.p U = 0 ↔ compactBall U)
    (T U : Op X) (hu : U ∈ orbitIdeal W.x) :
    Tendsto (fun k => W.test k (fun i => evaluation U i • T)) atTop (𝓝 0) := by
  have he := compact_weak _ _ ((hk _).mp (R.remainder (T*U))) W.unit W.weak
  have ht : Tendsto (fun n => (T*U) (W.x n)) atTop (𝓝 0) := W.left_ideal hu T
  have hs : Tendsto (fun n => R.s (R.p (T*U)) (W.x n)) atTop (𝓝 0) := by
    simpa [ContinuousLinearMap.sub_apply] using ht.sub he
  simp only [test,LinearMap.comp_apply,on_simple]
  exact squeeze_zero_norm (fun n => W.probe n _) (by simpa using hs.norm)

theorem kills_span (hk : ∀ U, R.p U = 0 ↔ compactBall U)
    (F : Tests X → Op X) (hF : F ∈ elementary (Op X) ((orbitIdeal W.x).map evaluation)) :
    Tendsto (fun k => W.test k F) atTop (𝓝 0) := by
  induction hF using Submodule.span_induction with
  | mem f h =>
    obtain ⟨T,_,⟨U,hu,rfl⟩,rfl⟩ := h
    exact W.kills_rank_one hk T U hu
  | zero => simp
  | add x y _ _ hx hy => simpa using hx.add hy
  | smul a x _ hx => simpa using hx.const_smul a

theorem right_ideal (hk : ∀ U, R.p U = 0 ↔ compactBall U)
    {U : Op X} (hu : U ∈ orbitIdeal W.x) (T : Op X) : U*T ∈ orbitIdeal W.x := by
  have h : U*T - T*U ∈ orbitIdeal W.x := by
    apply compact_weak _ _ ((hk _).mp _) W.unit W.weak
    rw [map_sub,R.comm,sub_self]
  simpa only [sub_add_cancel] using (orbitIdeal W.x).add_mem h (W.left_ideal hu T)
end WindowTest
end Hardy
