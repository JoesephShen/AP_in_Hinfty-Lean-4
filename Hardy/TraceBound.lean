import Hardy.TraceRealization
noncomputable section
namespace Hardy
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {T U : Op E}

theorem Expansion.majorant (a : Expansion T) (V : Op E) (i : ℕ) :
    ‖a.f i (V (a.x i))‖ ≤ (‖a.f i‖ * ‖a.x i‖) * ‖V‖ := by
  apply le_trans ((a.f i).le_opNorm _)
  apply le_trans (mul_le_mul_of_nonneg_left (V.le_opNorm _) (norm_nonneg _))
  exact le_of_eq (by ring)

theorem Expansion.op_bound (a : Expansion T) : ‖T‖ ≤ a.cost := by
  apply ContinuousLinearMap.opNorm_le_bound _ (tsum_nonneg fun _ => by positivity)
  intro x
  have h (i : ℕ) : ‖a.f i x • a.x i‖ ≤ ‖a.f i‖ * ‖a.x i‖ * ‖x‖ := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right ((a.f i).le_opNorm x) (norm_nonneg _)).trans
      (le_of_eq (by ring))
  have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg _) h (a.total.mul_right ‖x‖)
  rw [← (a.act x).tsum_eq]
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum h
    (a.total.mul_right ‖x‖)).trans (by rw [tsum_mul_right]))

theorem trace_bound (a : Expansion T) (b : Expansion U) :
    ‖tracePair T U‖ ≤ a.cost * b.cost := by
  rw [trace_formula a b]
  have h := a.majorant U
  have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg _) h (a.total.mul_right ‖U‖)
  apply le_trans (norm_tsum_le_tsum_norm hs)
  apply le_trans (hs.tsum_le_tsum h (a.total.mul_right ‖U‖))
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_left b.op_bound (tsum_nonneg fun _ => by positivity)

theorem trace_add_right (h : Nuclear T) (V W : Op E) :
    tracePair T (V+W) = tracePair T V + tracePair T W := by
  have hs (U : Op E) := Summable.of_norm_bounded
    (h.some.total.mul_right ‖U‖) (h.some.majorant U)
  simp only [tracePair,dite_eq_left h,Expansion.value,ContinuousLinearMap.add_apply,map_add]
  exact (hs V).tsum_add (hs W)

theorem trace_smul_right (h : Nuclear T) (c : ℂ) (V : Op E) :
    tracePair T (c • V) = c * tracePair T V := by
  simp only [tracePair,dite_eq_left h,Expansion.value,ContinuousLinearMap.smul_apply,
    map_smul,smul_eq_mul,tsum_mul_left]
end Hardy
