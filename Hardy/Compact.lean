import Hardy.Calkin

noncomputable section
namespace Hardy
open Filter Topology
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem uniform_compact (T : ℕ → E →L[ℂ] E) (C : ℝ) (hc : 0 ≤ C)
    (hb : ∀ n x, ‖T n x‖ ≤ C * ‖x‖)
    (h : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 x))
    (K : Set E) (hk : IsCompact K) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ‖T n x - x‖ < ε := by
  obtain ⟨s,_,hs,hcov⟩ := finite_cover_balls_of_compact hk
    (by positivity : 0 < ε/2/(C+1))
  have hall : ∀ᶠ n in atTop, ∀ y ∈ s, ‖T n y - y‖ < ε/2 := by
    apply (Filter.eventually_all_finite hs).mpr
    intro y _
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (h y) _ (half_pos he)
  filter_upwards [hall] with n hn
  intro x hx
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hcov hx)
  rw [Metric.mem_ball,dist_eq_norm] at hxy
  have hh := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hxy
  have eq : T n x - x = (T n (x-y) - (x-y)) + (T n y - y) := by
    rw [map_sub]; abel
  rw [eq]
  apply lt_of_le_of_lt (norm_add_le _ _)
  linarith [norm_sub_le (T n (x-y)) (x-y),hb n (x-y),hn y hy]

theorem bounded_ap (T : ℕ → E →L[ℂ] E) (C : ℝ) (hc : 0 ≤ C)
    (hb : ∀ n x, ‖T n x‖ ≤ C * ‖x‖)
    (h : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 x))
    (fin : ∀ n, ∃ r, RankLE E r (T n)) : AP E := by
  intro K hk ε he
  obtain ⟨n,hn⟩ := (uniform_compact T C hc hb h K hk ε he).exists
  obtain ⟨r,hr⟩ := fin n
  exact ⟨r,T n,hr,hn⟩

def sandwich (P : Op X) : Op (Op X) :=
  let m := ContinuousLinearMap.compL ℂ X X X
  (m P).comp (m.flip P)

theorem sandwich_rank (P : Op X) {n : ℕ} (h : RankLE X n P) :
    ∃ r, RankLE (Op X) r (sandwich P) := by
  classical
  obtain ⟨φ,v,hp⟩ := h
  let e := Fintype.equivFin (Fin n × Fin n)
  let a (ij : Fin n × Fin n) : Op X →L[ℂ] ℂ :=
    (φ ij.2).comp ((ContinuousLinearMap.apply ℂ X) (v ij.1))
  let b (ij : Fin n × Fin n) : Op X := (φ ij.1).smulRight (v ij.2)
  refine ⟨_,fun i => a (e.symm i),fun i => b (e.symm i),fun U => ?_⟩
  rw [show (∑ i, a (e.symm i) U • b (e.symm i)) = ∑ ij, a ij U • b ij from
      Equiv.sum_comp e.symm (fun ij => a ij U • b ij), Fintype.sum_prod_type]
  apply ContinuousLinearMap.ext
  intro x
  change P (U (P x)) = _
  rw [hp x, map_sum, map_sum]
  simp only [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,hp,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change φ i x • φ j (U (v i)) • v j = φ j (U (v i)) • φ i x • v j
  exact smul_comm _ _ _

namespace Representation
variable (R : Representation X)

def retractK : Op X →L[ℂ] ↥R.p.ker :=
  (ContinuousLinearMap.id ℂ (Op X) - R.s.comp R.p).codRestrict R.p.ker R.remainder

theorem retract_id (U : ↥R.p.ker) : R.retractK U.val = U := by
  apply Subtype.ext
  change U.val - R.s (R.p U.val) = U.val
  rw [show R.p U.val = 0 from U.property,map_zero,sub_zero]

theorem kernel_ap (P : ℕ → Op X) (C : ℝ) (hb : ∀ n, ‖P n‖ ≤ C)
    (fin : ∀ n, ∃ r, RankLE X r (P n))
    (conv : ∀ U : ↥R.p.ker, Tendsto (fun n => P n * U.val * P n) atTop (𝓝 U.val)) :
    AP ↥R.p.ker := by
  let T := fun n => R.retractK.comp ((sandwich (P n)).comp R.p.ker.subtypeL)
  apply bounded_ap T (2 * (C*C)) (mul_nonneg (by norm_num) (mul_self_nonneg _))
  · intro n U
    change ‖R.retractK (P n * U.val * P n)‖ ≤ _
    have hc := (norm_nonneg _).trans (hb n)
    have h := (norm_mul_le (P n * U.val) (P n)).trans
      (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb n)
        (norm_nonneg U.val))) (hb n) (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)))
    rw [mul_assoc (2:ℝ)]
    have hk (V : Op X) : ‖R.retractK V‖ ≤ 2 * ‖V‖ := by
      change ‖V - R.s (R.p V)‖ ≤ _
      linarith [norm_sub_le V (R.s (R.p V)), R.shortS (R.p V), R.shortP V]
    apply le_trans (hk _)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact h.trans (by change C * ‖U.val‖ * C ≤ C * C * ‖U.val‖; exact le_of_eq (by ring))
  · intro U
    have hh := (R.retractK.continuous.tendsto _).comp (conv U)
    rw [R.retract_id] at hh
    exact hh
  · intro n
    obtain ⟨_,hr⟩ := fin n
    obtain ⟨r,h⟩ := sandwich_rank _ hr
    exact ⟨r,compress h _ _⟩
end Representation
end Hardy

