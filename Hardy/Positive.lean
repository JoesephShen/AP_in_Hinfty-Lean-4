import Hardy.Levels

noncomputable section
namespace Hardy
open Filter Topology
variable {Ω : Type}

abbrev Kernel (Ω : Type) := Ω → ℂ

def UniformClosed (W : Submodule ℂ (Kernel Ω)) :=
  ∀ f : Kernel Ω, (∀ ε : ℝ, 0 < ε → ∃ g ∈ W, ∀ w, ‖f w - g w‖ < ε) → f ∈ W

/-- At one vertex W consists of positive powers of its phase times
earlier data, with uniform limits. Only invariance by a single shift
is used, even for the full rational multiplier. -/
theorem one_factor {W : Submodule ℂ (Kernel Ω)} (hc : UniformClosed W)
    (z R : Kernel Ω) (hz : ∀ w, ‖z w‖ ≤ 1) (hr : z*R ∈ W)
    (shift : ∀ f ∈ W, z*f ∈ W) (B : ℝ) (hb : ∀ w, ‖R w‖ ≤ B)
    {t : ℝ} (ht : 0 < t) (hs : t ≤ 1/1024) :
    (fun w => factor t (z w) * R w) - R ∈ W := by
  let r := 1-24*t
  have h0 : 0 ≤ r := by unfold r; linarith
  have h1 : r < 1 := by unfold r; linarith
  let D : Kernel Ω := (fun w => factor t (z w) * R w) - R
  have fix (w : Ω) : D w = ((r:ℂ)-1)*(z w*R w) + (r:ℂ)*(z w*D w) := by
    have hh : ‖(r:ℂ)*z w‖ < 1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h0]
      exact lt_of_le_of_lt (mul_le_of_le_one_right h0 (hz w)) h1
    have hn : 1 - (r:ℂ)*z w ≠ 0 := sub_ne_zero.mpr (by
      intro e
      rw [← e,norm_one] at hh
      exact lt_irrefl _ hh)
    change (1-z w)/(1-(r:ℂ)*z w)*R w - R w = ((r:ℂ)-1)*(z w*R w) +
      (r:ℂ)*(z w*((1-z w)/(1-(r:ℂ)*z w)*R w-R w))
    have hdiv := div_mul_cancel₀ (1-z w) hn
    calc
      _ = ((r:ℂ)-1)*(z w*R w) + (r:ℂ)*(z w*((1-z w)/(1-(r:ℂ)*z w)*R w-R w)) +
          (((1-z w)/(1-(r:ℂ)*z w))*(1-(r:ℂ)*z w)-(1-z w))*R w := by ring
      _ = _ := by rw [hdiv,sub_self,zero_mul,add_zero]
  have approx (n : ℕ) : ∃ f ∈ W, ∀ w, ‖D w - f w‖ ≤ r^n * (3*B) := by
    induction n with
    | zero =>
      refine ⟨0,W.zero_mem,fun w => ?_⟩
      simp only [Pi.zero_apply,sub_zero,pow_zero,one_mul,D,Pi.sub_apply]
      apply le_trans (norm_sub_le _ _)
      rw [norm_mul]
      nlinarith [hb w,mul_le_mul_of_nonneg_right (factor_le t ht hs _ (hz w))
        (norm_nonneg (R w)),norm_nonneg (R w)]
    | succ n ih =>
      obtain ⟨f,hf,he⟩ := ih
      refine ⟨((r:ℂ)-1) • (z*R) + (r:ℂ) • (z*f),
        W.add_mem (W.smul_mem _ hr) (W.smul_mem _ (shift _ hf)),fun w => ?_⟩
      simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
      rw [fix w,add_sub_add_left_eq_sub,← mul_sub,← mul_sub,norm_mul,norm_mul,
        Complex.norm_real,Real.norm_of_nonneg h0,pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (norm_nonneg _) (hz w)).trans (he w)) h0
  apply hc
  intro ε hε
  have lim : Tendsto (fun n : ℕ => r^n * (3*B)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (3*B)
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨f,hf,he⟩ := approx n
  exact ⟨f,hf,fun w => lt_of_le_of_lt (he w) hn⟩

def factors (t : ℝ) (zs : List (Kernel Ω)) (R : Kernel Ω) : Kernel Ω :=
  fun w => multiplier t (zs.map fun z => z w) * R w

theorem many_factors {W : Submodule ℂ (Kernel Ω)} (hc : UniformClosed W)
    (R : Kernel Ω) (B : ℝ) (hb : ∀ w, ‖R w‖ ≤ B)
    {t : ℝ} (ht : 0 < t) (hs : t ≤ 1/1024) (zs : List (Kernel Ω))
    (h : ∀ z ∈ zs, (∀ w, ‖z w‖ ≤ 1) ∧ z*R ∈ W ∧ ∀ f ∈ W, z*f ∈ W) :
    factors t zs R - R ∈ W ∧ ∃ C : ℝ, ∀ w, ‖factors t zs R w‖ ≤ C := by
  induction zs with
  | nil =>
    have he : factors t [] R = R := by funext w; simp [factors,multiplier]
    rw [he,sub_self]
    exact ⟨W.zero_mem,B,hb⟩
  | cons z zs ih =>
    obtain ⟨hz,hr,hf⟩ := h z (by simp)
    obtain ⟨hm,C,hC⟩ := ih (fun y hy => h y (by simp [hy]))
    have hh : z * factors t zs R ∈ W := by
      simpa only [mul_sub,sub_add_cancel] using W.add_mem (hf _ hm) hr
    have e : factors t (z::zs) R = fun w => factor t (z w) * factors t zs R w := by
      funext w
      simp [factors,multiplier,mul_assoc]
    rw [e]
    constructor
    · have hsum := W.add_mem (one_factor hc z _ hz hh hf C hC ht hs) hm
      rw [sub_add_sub_cancel] at hsum
      exact hsum
    · refine ⟨(1+14*t)*C,fun w => ?_⟩
      rw [norm_mul]
      exact mul_le_mul (factor_le t ht hs _ (hz w)) (hC w) (norm_nonneg _) (by positivity)
end Hardy


