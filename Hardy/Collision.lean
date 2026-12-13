import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Local estimates for the analytic multiplier. We write t = 1/q. -/
noncomputable section
namespace Hardy

def factor (t : ℝ) (z : ℂ) := (1-z)/(1-((1-24*t : ℝ) : ℂ)*z)

theorem factor_le (t : ℝ) (ht : 0 < t) (hs : t ≤ 1/1024)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖factor t z‖ ≤ 1+14*t := by
  let r := 1-24*t
  have hr : 0 ≤ r := by unfold r; linarith
  have h1 : ‖z-(r : ℂ)‖ ≤ ‖1-(r : ℂ)*z‖ := by
    have hh : 0 ≤ (1-r^2)*(1-‖z‖^2) := by
      have hr' : r ≤ 1 := by unfold r; linarith
      exact mul_nonneg (by nlinarith) (by nlinarith [norm_nonneg z])
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] 
    rw [← Complex.normSq_eq_norm_sq] at hh
    simp [Complex.normSq_apply] at hh ⊢
    linarith
  have h2 := norm_sub_le (1-(r : ℂ)*z) (z-(r : ℂ))
  rw [show 1-(r : ℂ)*z-(z-(r : ℂ)) = ((1+r : ℝ) : ℂ)*(1-z) by push_cast; ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1+r)] at h2
  have h3 : 2 ≤ (1+14*t)*(1+r) := by
    unfold r
    nlinarith
  unfold factor
  rw [norm_div]
  by_cases h : ‖1-(r : ℂ)*z‖ = 0
  · change ‖1-z‖ / ‖1-(r : ℂ)*z‖ ≤ _
    rw [h, div_zero]; positivity
  apply (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))).2
  apply le_of_mul_le_mul_left _ (show 0 < 1+r by linarith)
  nlinarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg (1-(r : ℂ)*z))]

theorem near_le (t : ℝ) (ht : 0 < t) (hs : t ≤ 1/1024)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (h : ‖1-z‖ ≤ 7*t) : ‖factor t z‖ ≤ 7/24 := by
  have h1 := norm_sub_norm_le (1 : ℂ) (((1-24*t : ℝ) : ℂ)*z)
  rw [norm_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ 1-24*t by linarith)] at h1
  have h2 : 24*t ≤ ‖1-((1-24*t : ℝ) : ℂ)*z‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ 1-24*t by linarith)]
  unfold factor
  rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) h2)]
  linarith

def multiplier (t : ℝ) (zs : List ℂ) := (zs.map (factor t)).prod

theorem mult_le (t : ℝ) (ht : 0 < t) (hs : t ≤ 1/1024)
    (zs : List ℂ) (n : zs.length ≤ 4) (hz : ∀ z ∈ zs, ‖z‖ ≤ 1) :
    ‖multiplier t zs‖ ≤ 1+16*zs.length*t := by
  induction zs with
  | nil => simp [multiplier]
  | cons a l ih =>
    simp only [List.length_cons] at n
    have h := ih (by omega) (by intro z h; exact hz z (by simp [h]))
    have hl : (l.length : ℝ) ≤ 3 := by exact_mod_cast (show l.length ≤ 3 by omega)
    rw [show multiplier t (a::l) = factor t a * multiplier t l by simp [multiplier],
      norm_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
    apply le_trans (mul_le_mul (factor_le t ht hs a (hz a (by simp))) h (norm_nonneg _) (by positivity))
    have hh := mul_le_mul_of_nonneg_right hl (sq_nonneg t)
    nlinarith

theorem multiplier_bounds (t : ℝ) (ht : 0 < t) (hs : t ≤ 1/1024)
    (zs : List ℂ) (n : zs.length ≤ 4) (hz : ∀ z ∈ zs, ‖z‖ ≤ 1) :
    ‖multiplier t zs‖ ≤ 1+64*t ∧
    ((∃ z ∈ zs, ‖1-z‖ ≤ 7*t) → ‖multiplier t zs‖ ≤ 1/3) := by
  have aux (l : List ℂ) (hl : l.length ≤ 4) (h : ∀ z ∈ l, ‖z‖ ≤ 1) :
      ‖multiplier t l‖ ≤ 1+64*t := by
    have hn : (l.length : ℝ) ≤ 4 := by exact_mod_cast hl
    nlinarith [mult_le t ht hs l hl h]
  refine ⟨aux zs n hz, ?_⟩
  rintro ⟨z,hz',hn⟩
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hz'
  have eq : multiplier t (l ++ z :: r) = factor t z * multiplier t (l ++ r) := by
    simp [multiplier, mul_left_comm, mul_assoc]
  rw [eq, norm_mul]
  have h := aux (l ++ r) (by simp at n ⊢; omega)
    (by intro x hx; exact hz x (by simp at hx ⊢; tauto))
  nlinarith [mul_le_mul (near_le t ht hs z (hz z hz') hn) h (norm_nonneg _) (by norm_num)]

end Hardy
