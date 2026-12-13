import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Hardy

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Presentation by n rank-one terms, allowing zero terms. -/
def RankLE (n : ℕ) (T : E →L[ℂ] E) : Prop :=
  ∃ (φ : Fin n → E →L[ℂ] ℂ) (v : Fin n → E), ∀ x, T x = ∑ i, φ i x • v i

def AP : Prop :=
  ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (T : E →L[ℂ] E), RankLE E n T ∧ ∀ x ∈ K, ‖T x - x‖ < ε

def UAP : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∃ r : ℕ, ∀ v : Fin n → E,
    ∃ T : E →L[ℂ] E, RankLE E r T ∧ ‖T‖ ≤ C ∧ ∀ i, T (v i) = v i

variable {E} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem compress {n : ℕ} {T : F →L[ℂ] F} (h : RankLE F n T)
    (j : E →L[ℂ] F) (p : F →L[ℂ] E) : RankLE E n (p.comp (T.comp j)) := by
  obtain ⟨φ,v,hT⟩ := h
  refine ⟨fun i => (φ i).comp j, fun i => p (v i), fun x => ?_⟩
  simp [ContinuousLinearMap.comp_apply, hT, map_sum]

theorem AP.retract (h : AP F) (j : E →L[ℂ] F) (p : F →L[ℂ] E)
    (hj : ∀ x, p (j x) = x) : AP E := by
  intro K hK ε he
  obtain ⟨n,T,hr,ht⟩ := h _ (hK.image j.continuous) (ε/(‖p‖+1)) (by positivity)
  refine ⟨n,_,compress hr j p,fun x hx => ?_⟩
  have hh := (lt_div_iff₀ (by positivity : 0 < ‖p‖+1)).mp (ht (j x) ⟨x,hx,rfl⟩)
  change ‖p (T (j x)) - x‖ < ε
  have hb := p.le_opNorm (T (j x) - j x)
  rw [map_sub, hj] at hb
  nlinarith [norm_nonneg (T (j x) - j x)]

theorem UAP.retract (h : UAP F) (j : E →L[ℂ] F) (p : F →L[ℂ] E)
    (hj : ∀ x, p (j x) = x) : UAP E := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨‖p‖*(C*‖j‖), by positivity,fun n => ?_⟩
  obtain ⟨r,hr⟩ := h n
  refine ⟨r,fun v => ?_⟩
  obtain ⟨T,ht,hb,hfix⟩ := hr (fun i => j (v i))
  refine ⟨_,compress ht j p,?_,fun i => ?_⟩
  · exact (p.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      ((T.opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg j))) (norm_nonneg p))
  · change p (T (j (v i))) = _
    rw [hfix,hj]

theorem UAP.ap (h : UAP E) : AP E := by
  classical
  obtain ⟨C,hC,h⟩ := h
  intro K hk ε he
  obtain ⟨s,_,hs,hcov⟩ := finite_cover_balls_of_compact hk
    (by positivity : 0 < ε/(C+1))
  letI : Fintype s := hs.fintype
  let e := Fintype.equivFin s
  obtain ⟨r,hr⟩ := h (Fintype.card s)
  obtain ⟨T,ht,hb,hfix⟩ := hr (fun i => (e.symm i).val)
  refine ⟨r,T,ht,fun x hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hcov hx)
  have hy' : T y = y := by simpa using hfix (e ⟨y,hy⟩)
  rw [Metric.mem_ball,dist_eq_norm] at hxy
  have hh := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hxy
  have eq : T x - x = T (x-y) - (x-y) := by rw [map_sub,hy', sub_sub_sub_cancel_right]
  rw [eq]
  refine lt_of_le_of_lt (norm_sub_le _ _) ?_
  nlinarith [T.le_opNorm (x-y), mul_le_mul_of_nonneg_right hb (norm_nonneg (x-y))]

end Hardy
