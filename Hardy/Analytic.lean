import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace Hardy

/-- The order on frequencies, with the most significant digit first. -/
def encode (b : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::v => a*b^v.length + encode b v

def leading : List ℤ → ℤ
  | [] => 0
  | a::v => if a = 0 then leading v else a

theorem digits_bound (b : ℤ) (hb : 0 < b) (v : List ℤ)
    (hv : ∀ a ∈ v, |a| < b) : |encode b v| < b^v.length := by
  induction v with
  | nil => simp [encode]
  | cons a v ih =>
    have ha := hv a (by simp)
    have h := ih (fun x hx => hv x (by simp [hx]))
    rw [encode,List.length_cons,pow_succ]
    apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_mul, abs_of_pos (pow_pos hb _)]
    nlinarith [mul_le_mul_of_nonneg_right (show |a| ≤ b-1 by omega)
      (show 0 ≤ b^v.length by positivity)]

theorem digits_sign (b : ℤ) (hb : 0 < b) (v : List ℤ)
    (hv : ∀ a ∈ v, |a| < b) :
    (0 < encode b v ↔ 0 < leading v) ∧ (encode b v = 0 ↔ leading v = 0) := by
  induction v with
  | nil => simp [encode,leading]
  | cons a v ih =>
    have hvs : ∀ x ∈ v, |x| < b := fun x hx => hv x (by simp [hx])
    have h := abs_lt.mp (digits_bound b hb v hvs)
    by_cases ha : a = 0
    · simpa [encode,leading,ha] using ih hvs
    simp only [leading,if_neg ha,encode]
    have hp : 0 < b^v.length := by positivity
    rcases lt_or_gt_of_ne ha with hh | hh
    · have h' := mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) hp.le
      constructor <;> constructor <;> intro <;> linarith
    · have h' := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) hp.le
      constructor <;> constructor <;> intro <;> linarith

theorem fejer_sign (a : ℕ) (v : List ℤ) (hv : ∀ z ∈ v, |z| ≤ 2*(a:ℤ)) :
    (0 < encode (4*a+1) v ↔ 0 < leading v) ∧
    (encode (4*a+1) v = 0 ↔ leading v = 0) := by
  apply digits_sign _ (by omega)
  intro z hz
  have := hv z hz
  omega

/-- Full pointwise estimate for two consecutive rational windows. -/
def peak (ε : ℝ) (z : ℂ) := (ε:ℂ)/((ε:ℂ)+1-z)

theorem peak_bound {ε : ℝ} (he : 0 < ε) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖peak ε z‖ ≤ 1 := by
  have h := norm_sub_norm_le ((ε:ℂ)+1) z
  rw [← Complex.ofReal_one,← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at h
  push_cast at h
  have hd : ε ≤ ‖(ε:ℂ)+1-z‖ := by linarith
  rw [peak,norm_div,Complex.norm_real,Real.norm_of_nonneg he.le]
  exact (div_le_one (he.trans_le hd)).mpr hd

theorem window_step {ε δ : ℝ} (hd : 0 < δ) (he : δ ≤ ε)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(peak ε z - peak δ z)^2‖ ≤ ‖peak ε z‖^2 - ‖peak δ z‖^2 := by
  have he' := lt_of_lt_of_le hd he
  let w := 1-z
  have hw : 0 ≤ w.re := by
    simp only [w,Complex.sub_re,Complex.one_re]
    linarith [Complex.re_le_norm z]
  have den (d : ℝ) (h : 0 < d) : (d:ℂ)+w ≠ 0 := by
    intro hn
    have hu := congrArg Complex.re hn
    simp at hu
    linarith
  have id (d : ℝ) : peak d z = d/((d:ℂ)+w) := by
    simp [peak,w,sub_eq_add_neg,add_assoc]
  let r := (ε:ℂ)*((δ:ℂ)+w)/((δ:ℂ)*((ε:ℂ)+w))
  have hr : r * peak δ z = peak ε z := by
    rw [id,id]
    unfold r
    have hδ : (δ:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp [den δ hd,den ε he',hδ]
  have hreal : 1 ≤ r.re := by
    have hu : 0 < Complex.normSq ((δ:ℂ)*((ε:ℂ)+w)) :=
      Complex.normSq_pos.mpr (mul_ne_zero (by exact_mod_cast hd.ne') (den ε he'))
    unfold r
    rw [Complex.div_re,← add_div,le_div_iff₀ hu]
    simp only [Complex.normSq_apply,Complex.mul_re,Complex.add_re,Complex.ofReal_re,
      Complex.mul_im,Complex.add_im,Complex.ofReal_im,zero_mul,zero_add,sub_zero]
    have hp : 0 ≤ δ*(ε-δ)*(ε*w.re+w.re^2+w.im^2) := by
      have hh := sub_nonneg.mpr he
      positivity
    linarith
  have hsq : ‖r-1‖^2 ≤ ‖r‖^2-1 := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
      Complex.one_im,sub_zero]
    linarith
  rw [← hr, ← sub_one_mul, norm_pow,norm_mul,norm_mul,mul_pow,mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖peak δ z‖)]

theorem window_sum {e : ℕ → ℝ} (hp : ∀ k, 0 < e k) (hm : ∀ k, e (k+1) ≤ e k)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (m n : ℕ) :
    (∑ i ∈ Finset.range n, ‖(peak (e (m+i)) z - peak (e (m+i+1)) z)^2‖)
      ≤ ‖peak (e m) z‖^2 - ‖peak (e (m+n)) z‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,← Nat.add_assoc]
    linarith [window_step (hp (m+n+1)) (hm (m+n)) hz]
end Hardy
