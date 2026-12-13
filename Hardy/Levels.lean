import Hardy.Walk
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace Hardy
open Filter Topology

/-- Finite data for Lemma 2. Q is the quotient, R the space of representatives.
The identity 'represents' is the analytic correction condition, not an estimate.
The diagonal can be composed with any norm-one functional taking [1] to 1. -/
structure Levels (Q R Ω σ : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] where
  avg : ℕ → Q
  contract : ∀ n, ‖avg n‖ ≤ 1
  corrected : ℕ → R
  val : R → Ω → ℂ
  classOf : R → Q
  quotient : ∀ r C, 0 ≤ C → (∀ w, ‖val r w‖ ≤ C) → ‖classOf r‖ ≤ C
  represents : ∀ n, avg n - avg (n+1) = ((1/2 : ℝ)^n : ℝ) • classOf (corrected n)
  postorder : ∀ n w, val (corrected n) w = 0 ∨
    ∃ (b : Bool) (u : Tree n (1/1024) b), val (corrected n) w = run u true 0
  diag : Q →L[ℂ] ℂ
  diag_bound : ∀ q, ‖diag q‖ ≤ ‖q‖
  diagonal : ∀ n, diag (avg n) = 1
  slice : σ → Q →L[ℂ] ℂ
  depth : σ → ℕ
  finite : ∀ x n, depth x < n → slice x (avg n) = 0

variable {Q R Ω σ : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  (L : Levels Q R Ω σ)

theorem Levels.difference (n : ℕ) :
    dist (L.avg n) (L.avg (n+1)) ≤ 8*(1/2:ℝ)^n := by
  have hn : ‖L.classOf (L.corrected n)‖ ≤ 8 := by
    refine L.quotient _ _ (by norm_num) (fun w => ?_)
    rcases L.postorder n w with h | ⟨b,u,he⟩
    · simp [h]
    · rw [he]; exact tree_bound u
  rw [dist_eq_norm,L.represents,norm_smul,Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

theorem Levels.limit [CompleteSpace Q] :
    ∃ G : Q, Tendsto L.avg atTop (𝓝 G) ∧ ‖G‖ = 1 ∧ L.diag G = 1 ∧
       ∀ x, L.slice x G = 0 := by
  obtain ⟨G,hG⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) 8 (by norm_num) L.difference)
  have hd : L.diag G = 1 := tendsto_nhds_unique_of_eventuallyEq
    ((L.diag.continuous.tendsto G).comp hG) tendsto_const_nhds
    (Eventually.of_forall L.diagonal)
  have h1 := L.diag_bound G
  rw [hd,norm_one] at h1
  refine ⟨G,hG,le_antisymm (le_of_tendsto hG.norm (Eventually.of_forall L.contract)) h1,hd,?_⟩
  intro x
  exact tendsto_nhds_unique_of_eventuallyEq
    (((L.slice x).continuous.tendsto G).comp hG) tendsto_const_nhds
    ((eventually_gt_atTop (L.depth x)).mono fun n hn => L.finite x n hn)
end Hardy
