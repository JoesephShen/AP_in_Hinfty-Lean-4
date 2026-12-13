import Hardy.Analytic
import Hardy.Exactness
noncomputable section
namespace Hardy
open Filter Topology

def scale (k : ℕ) := (1/2 : ℝ)^k
def epsilon (k : ℕ) := scale (k*k)
def window (k : ℕ) (z : ℂ) := (peak (epsilon k) z - peak (epsilon (k+1)) z)^2

theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity
theorem scale_le (k : ℕ) : scale k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)
theorem scale_zero : Tendsto scale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
theorem eps_pos (k : ℕ) : 0 < epsilon k := scale_pos _
theorem eps_succ (k : ℕ) : epsilon (k+1) = epsilon k * scale k ^ 2 / 2 := by
  unfold epsilon scale
  rw [show (k+1)*(k+1) = k*k + k*2 + 1 by ring,pow_succ,pow_add,pow_mul]
  ring
theorem eps_le (k : ℕ) : epsilon (k+1) ≤ epsilon k := by
  rw [eps_succ]
  have h := pow_le_one₀ (scale_pos k).le (scale_le k) (n := 2)
  nlinarith [eps_pos k,mul_le_of_le_one_right (eps_pos k).le h]

theorem chord (s : ℝ) (hp : 0 < s) (hs : s ≤ 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖1-z‖ = s := by
  let a := 1 - s^2/2
  have ha : 0 ≤ 1-a^2 := by
    have h : 0 ≤ a := by unfold a; nlinarith
    have hh : a ≤ 1 := by unfold a; nlinarith
    nlinarith
  let z : ℂ := ⟨a,Real.sqrt (1-a^2)⟩
  have he : ‖z‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    change a*a + Real.sqrt (1-a^2)*Real.sqrt (1-a^2) = 1
    rw [Real.mul_self_sqrt ha]; ring
  have hd : ‖1-z‖^2 = s^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,zero_sub,z,
      neg_mul_neg,Real.mul_self_sqrt ha]
    unfold a
    ring
  exact ⟨z,by nlinarith [norm_nonneg z],by nlinarith [norm_nonneg (1-z)]⟩

theorem peak_den {z : ℂ} (hz : ‖z‖ ≤ 1) {e : ℝ} (he : 0 < e) :
    e ≤ ‖(e:ℂ)+1-z‖ ∧ ‖1-z‖ ≤ ‖(e:ℂ)+1-z‖ := by
  have hr : 0 ≤ 1-z.re := by linarith [Complex.re_le_norm z]
  constructor
  · have hb := Complex.re_le_norm ((e:ℂ)+1-z)
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.one_re] at hb
    linarith
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.add_re,Complex.ofReal_re,
      Complex.one_re,Complex.sub_im,Complex.add_im,Complex.one_im,Complex.ofReal_im]
    nlinarith [mul_nonneg he.le hr]

theorem window_peak (k : ℕ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖1-window k z‖ ≤ 6 * scale k := by
  let e := epsilon k
  let r := scale k
  have he : 0 < e := eps_pos _
  have hr : 0 < r := scale_pos _
  obtain ⟨z,hz,hch⟩ := chord (e*r) (mul_pos he hr)
    ((mul_le_of_le_one_right he.le (scale_le k)).trans (scale_le _))
  refine ⟨z,hz,?_⟩
  have hd := (peak_den hz.le he).1
  have hn := norm_pos_iff.mp (he.trans_le hd)
  have h1 : ‖1 - peak e z‖ ≤ r := by
    nth_rw 1 [← div_self hn]
    rw [peak,div_sub_div_same,show (e:ℂ)+1-z-e = 1-z by ring,norm_div,hch]
    apply (div_le_iff₀ (he.trans_le hd)).mpr
    nlinarith
  have h2 : ‖peak (epsilon (k+1)) z‖ ≤ r := by
    have h := (peak_den hz.le (eps_pos (k+1))).2
    rw [hch] at h
    rw [peak,norm_div,Complex.norm_real,Real.norm_of_nonneg (eps_pos _).le]
    apply (div_le_iff₀ ((mul_pos he hr).trans_le h)).mpr
    rw [eps_succ] at h ⊢
    change e*r^2/2 ≤ _
    nlinarith [mul_le_mul_of_nonneg_left h hr.le,mul_nonneg he.le (sq_nonneg r)]
  let b := peak e z - peak (epsilon (k+1)) z
  have hb : ‖b‖ ≤ 2 := (norm_sub_le _ _).trans (by
    linarith [peak_bound he hz.le,peak_bound (eps_pos (k+1)) hz.le])
  have ha : ‖1-b‖ ≤ 2*r := by
    unfold b
    rw [← sub_add]
    linarith [norm_add_le (1-peak e z) (peak (epsilon (k+1)) z)]
  change ‖1-b^2‖ ≤ 6*r
  rw [show 1-b^2 = (1-b)*(1+b) by ring,norm_mul]
  have hh : ‖1+b‖ ≤ 3 := by simpa using
    (norm_add_le (1:ℂ) b).trans (by norm_num; linarith :  ‖(1:ℂ)‖ + ‖b‖ ≤ 3)
  nlinarith [mul_le_mul ha hh (norm_nonneg _) (by positivity)]

theorem window_budget {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, ‖window i z‖ ≤ 1 := by
  have h := window_sum eps_pos eps_le hz 0 n
  simp only [zero_add] at h
  apply h.trans
  nlinarith [peak_bound (eps_pos 0) hz,norm_nonneg (peak (epsilon 0) z), sq_nonneg ‖peak (epsilon n) z‖]
end Hardy
