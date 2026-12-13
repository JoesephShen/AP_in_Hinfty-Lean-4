import Hardy.Windows
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
noncomputable section
namespace Hardy
open Filter Topology

/-- Vitali's convergence theorem in the bounded series formulation on the disc. -/
axiom vitali_series (u : ℕ → ℂ → ℂ) (C : ℝ) (hc : 0 ≤ C)
    (hu : ∀ i, DifferentiableOn ℂ (u i) disc)
    (hb : ∀ z ∈ disc, ∀ n : ℕ, ∑ i ∈ Finset.range n, ‖u i z‖ ≤ C) :
    ∃ f : Hinf, ‖f‖ ≤ C ∧ ∀ z : disc, HasSum (fun i => u i z.val) (f.val z)

theorem peak_regular (e : ℝ) (he : 0 < e) :
    DifferentiableOn ℂ (peak e) closedDisc := by
  unfold peak
  apply DifferentiableOn.div (differentiableOn_const (e:ℂ))
    ((differentiableOn_const ((e:ℂ)+1)).sub differentiableOn_id)
  intro z hz
  have hh : ‖z‖ ≤ 1 := by simpa [closedDisc,Metric.mem_closedBall] using hz
  exact norm_pos_iff.mp (he.trans_le (peak_den hh he).1)

theorem window_regular (k : ℕ) : DifferentiableOn ℂ (window k) closedDisc :=
  ((peak_regular _ (eps_pos k)).sub (peak_regular _ (eps_pos (k+1)))).pow 2

def Glued (u : ℕ → ℂ → ℂ) (f : Hinf) :=
  ∀ z : disc, HasSum (fun i => window i z.val * u i z.val) (f.val z)

theorem glue (u : ℕ → ℂ → ℂ) (C : ℝ) (hc : 0 ≤ C)
    (hu : ∀ i, DifferentiableOn ℂ (u i) disc)
    (hb : ∀ i z, z ∈ disc → ‖u i z‖ ≤ C) :
    ∃ f : Hinf, ‖f‖ ≤ C ∧ Glued u f := by
  apply vitali_series (fun i z => window i z * u i z) C hc
  · intro i
    exact ((window_regular i).mono Metric.ball_subset_closedBall).mul (hu i)
  intro z hz n
  have hz' : ‖z‖ ≤ 1 := (show ‖z‖ < 1 by simpa [disc,Metric.mem_ball] using hz).le
  calc
    _ ≤ ∑ i ∈ Finset.range n, ‖window i z‖ * C := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb _ _ hz) (norm_nonneg _)
    _ ≤ C := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left hc (window_budget hz' n)

theorem glued_error {u : ℕ → ℂ → ℂ} {f : Hinf} (hf : Glued u f)
    (hb : ∀ i z, z ∈ disc → ‖u i z‖ ≤ 1) (k : ℕ) (z : disc) :
    ‖f.val z - u k z.val‖ ≤ 2 * ‖1-window k z.val‖ := by
  let v (i : ℕ) := window i z.val * u i z.val
  have lim : Tendsto (fun n => ∑ i ∈ Finset.range n, v i) atTop (𝓝 (f.val z)) :=
    (hf z).tendsto_sum_nat
  apply le_of_tendsto (lim.sub_const (u k z.val)).norm
  filter_upwards [eventually_gt_atTop k] with n hn
  have hkn := Finset.mem_range.mpr hn
  let s := (Finset.range n).erase k
  have h1 : ‖∑ i ∈ s, v i‖ ≤ ∑ i ∈ s, ‖window i z.val‖ := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
    unfold v
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb i _ z.property)
  have hz : ‖z.val‖ ≤ 1 := (show ‖z.val‖ < 1 by
    simpa [disc,Metric.mem_ball] using z.property).le
  have h2 := window_budget hz n
  rw [← Finset.sum_erase_add _ _ hkn] at h2
  have h3 := norm_sub_norm_le (1:ℂ) (window k z.val)
  norm_num at h3
  have h4 : ‖v k - u k z.val‖ ≤ ‖1-window k z.val‖ := by
    unfold v
    rw [← sub_one_mul,norm_mul,norm_sub_rev (1:ℂ)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb k _ z.property)
  change ‖(∑ i ∈ Finset.range n, v i) - u k z.val‖ ≤ _
  rw [← Finset.sum_erase_add _ _ hkn,add_sub_assoc]
  apply le_trans (norm_add_le _ _)
  unfold s at *
  linarith
end Hardy
