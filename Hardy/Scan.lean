import Hardy.Collision

noncomputable section
namespace Hardy

/- A scan is indexed by the two equality indicators and the accumulated error.
   The four constructors of Change describe possible label comparisons.
   No bound on R is among the hypotheses. -/
def cap : Bool → ℝ
  | true => 4
  | false => 6

inductive Change (t : ℝ) (zs : List ℂ) (e : ℂ) : Bool → Bool → Prop
  | hit {p p'} : (∃ z ∈ zs, ‖1-z‖ ≤ 7*t) → ‖e‖ ≤ 2 → Change t zs e p p'
  | apart : e = 0 → Change t zs e false false
  | lose : ‖e‖ ≤ 2 → Change t zs e true false
  | agree : ‖e‖ ≤ 14*t → Change t zs e true true

inductive Scan : Bool → ℝ → ℂ → Prop
  | start : Scan true 0 0
  | step {p p' : Bool} {r e : ℂ} {s t : ℝ} {zs : List ℂ} :
    Scan p s r → 0 < t → t ≤ 1/1024 → zs.length ≤ 4 →
    (∀ z ∈ zs, ‖z‖ ≤ 1) → Change t zs e p p' →
    Scan p' (s+t) (multiplier t zs*r+e)

theorem Scan.invariant {p s r} (h : Scan p s r) (hs : s ≤ 1/512) :
    0 ≤ s ∧ ‖r‖ ≤ cap p + 528*s := by
  induction h with
  | start => simp [cap]
  | @step p p' r e s t zs _ ht ht' hn hz hc ih =>
    obtain ⟨hl,hu⟩ := ih (by linarith)
    refine ⟨by linarith, ?_⟩
    have hu' : ‖r‖ ≤ 8 := by cases p <;> simp [cap] at hu <;> linarith
    obtain ⟨hm,hh⟩ := multiplier_bounds t ht ht' zs hn hz
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul]
    have hm' : ‖multiplier t zs‖ * ‖r‖ ≤ ‖r‖ + 512*t := by
      nlinarith [mul_le_mul_of_nonneg_right hm (norm_nonneg r)]
    cases hc with
    | hit h he =>
      have hmul := mul_le_mul_of_nonneg_right (hh h) (norm_nonneg r)
      cases p <;> cases p' <;> simp [cap] at hu ⊢ <;> linarith
    | apart h => rw [h, norm_zero]; linarith
    | lose he => simp [cap] at hu ⊢; linarith
    | agree he => linarith

theorem Scan.bound {p s r} (h : Scan p s r) (hs : s ≤ 1/512) : ‖r‖ ≤ 8 := by
  have hh := (h.invariant hs).2
  cases p <;> simp [cap] at hh <;> linarith

def cost : ℕ → ℝ
  | 0 => 0
  | n+1 => cost n + (1/1024)*(1/2)^n

theorem cost_bound (n : ℕ) : cost n ≤ 1/512 := by
  have h : cost n + (1/512)*(1/2)^n = 1/512 := by
    induction n with
    | zero => norm_num [cost]
    | succ n ih => rw [cost, pow_succ]; linarith
  linarith [show (0:ℝ) ≤ (1/2)^n by positivity]

theorem label_capacity (q : ℕ) (hq : 1024 ≤ q) :
    ((4*q)^2+1)^2 ≤ q^5 := by
  have h : (4*q)^2 + 1 ≤ 17*q^2 := by nlinarith
  calc
    _ ≤ (17*q^2)^2 := Nat.pow_le_pow_left h _
    _ = 289*q^4 := by ring
    _ ≤ q*q^4 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- If all three phases match, the defects of the three kernels add up. -/
theorem matched (a u v w : ℂ) (t : ℝ) (ha : ‖a‖ ≤ 1)
    (hu : ‖u-1‖ ≤ 7*t) (hv : ‖v-1‖ ≤ 7*t) (hw : ‖w-1‖ ≤ 7*t) :
    ‖a * (u - (v+w)/2)‖ ≤ 14*t := by
  have he : u-(v+w)/2 = (u-1)-((v-1)+(w-1))/2 := by ring
  rw [norm_mul, he]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) ha)
  apply le_trans (norm_sub_le _ _)
  rw [norm_div, Complex.norm_ofNat]
  linarith [norm_add_le (v-1) (w-1)]

end Hardy
