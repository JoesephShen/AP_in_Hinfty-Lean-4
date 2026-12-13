import Hardy.Obstruction
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Hardy
open Filter Topology
variable {A X : Type} [NormedCommRing A] [NormedAlgebra ℂ A]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- At each finite fibre the dual of the quotient has the norm of the
pullback. This is the norming and intertwining input, in supremum form. -/
structure Probe (A X : Type) [NormedCommRing A] [NormedAlgebra ℂ A]
    [NormedAddCommGroup X] [NormedSpace ℂ X] where
  s : A →L[ℂ] Op X
  p : Op X →L[ℂ] A
  x : ℕ → X
  coeff : ℕ → A →L[ℂ] ℂ
  ideal : ℕ → A
  vanishes : ∀ k f, coeff k (ideal k * f) = 0
  core : ∀ k f, IsLUB {r : ℝ | ∃ g : A, ‖g‖ ≤ 1 ∧ r = ‖coeff k (f*g)‖} ‖s f (x k)‖
  compact_error : ∀ U, Tendsto (fun k => (U - s (p U)) (x k)) atTop (𝓝 0)

variable (P : Probe A X)

theorem Probe.annihilate (k : ℕ) (u : A) :
    P.s (P.ideal k * u) (P.x k) = 0 := by
  apply norm_le_zero_iff.mp
  apply (P.core k _).2
  rintro r ⟨g,_,rfl⟩
  rw [mul_assoc,P.vanishes,norm_zero]

theorem Probe.orbit (k : ℕ) (f : A) (B : ℝ)
    (h : ∀ g : A, ‖g‖ ≤ 1 → ‖P.coeff k (f*g)‖ ≤ B) :
    ‖P.s f (P.x k)‖ ≤ B := by
  apply (P.core k f).2
  rintro r ⟨g,hg,rfl⟩
  exact h g hg

theorem Probe.test_bound (k : ℕ) (a b : A) :
    ‖P.coeff k (a*b)‖ ≤ ‖a‖ * ‖P.s b (P.x k)‖ := by
  by_cases ha : a = 0
  · simp [ha]
  have hpos := norm_pos_iff.mpr ha
  let c : ℂ := (‖a‖ : ℂ)⁻¹
  have hc : ‖c‖ = ‖a‖⁻¹ := by simp [c]
  have hn : ‖c • a‖ ≤ 1 := by rw [norm_smul,hc,inv_mul_cancel₀ hpos.ne']
  have h : ‖P.coeff k (b*(c • a))‖ ≤ ‖P.s b (P.x k)‖ :=
    (P.core k b).1 ⟨_,hn,rfl⟩
  rw [mul_smul_comm,mul_comm b,map_smul,norm_smul,hc] at h
  exact (inv_mul_le_iff₀ hpos).mp h

/-- The diagonal test kills each elementary boundary. -/
theorem Probe.test_zero (T U : Op X)
    (hU : Tendsto (fun k => U (P.x k)) atTop (𝓝 0)) :
    Tendsto (fun k => P.coeff k (P.p T * P.p U)) atTop (𝓝 0) := by
  have hs : Tendsto (fun k => P.s (P.p U) (P.x k)) atTop (𝓝 0) := by
    simpa [ContinuousLinearMap.sub_apply] using hU.sub (P.compact_error U)
  apply squeeze_zero_norm (fun n => P.test_bound n (P.p T) (P.p U))
  simpa using hs.norm.const_mul ‖P.p T‖

/-- The Taylor gap plus an error estimate in the orbit seminorm. -/
theorem Probe.window_transfer (g : A) (u : ℕ → A) (err : ℕ → ℝ)
    (hz : Tendsto err atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, ∀ b : A, ‖b‖ ≤ 1 →
       ‖P.coeff k ((g - P.ideal k * u k) * b)‖ ≤ err k) :
    Tendsto (fun k => P.s g (P.x k)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ hz
  filter_upwards [h] with k hk
  simpa [map_sub,ContinuousLinearMap.sub_apply,P.annihilate] using
    P.orbit k (g-P.ideal k*u k) (err k) hk

theorem choose_degrees (D : ℕ → ℕ → ℂ) (d : ℕ → ℂ)
    (h : ∀ k, Tendsto (D k) atTop (𝓝 (d k)))
    (h1 : Tendsto d atTop (𝓝 1)) :
    ∃ a : ℕ → ℕ, Tendsto (fun k => D k (a k)) atTop (𝓝 1) := by
  have hc (k : ℕ) : ∃ n, dist (D k n) (d k) < (1/2:ℝ)^k :=
    (Metric.tendsto_nhds.mp (h k) _ (by positivity)).exists
  choose a ha using hc
  refine ⟨a, ?_⟩
  have hd : Tendsto (fun k => D k (a k)-d k) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    intro k; rw [← dist_eq_norm]; exact (ha k).le
  simpa using hd.add h1
end Hardy
