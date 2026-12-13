import Hardy.Obstruction

noncomputable section
namespace Hardy

variable {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Concrete bounded derivations with pointwise left/right module actions.
The last condition is boundedness for the uniform norm over the slice index. -/
def IsDerivation (d : Op X → ι → Op X) :=
  (∀ U V, d (U+V) = d U + d V) ∧
  (∀ (c : ℂ) U, d (c • U) = c • d U) ∧
  (∀ U V i, d (U*V) i = U * d V i + d U i * V) ∧
  ∃ c : ℝ, 0 ≤ c ∧ ∀ T i, ‖d T i‖ ≤ c * ‖T‖

theorem bounded_derivation (F : ι → Op X) (h : RelCompact F) :
    IsDerivation (deriv F) := by
  obtain ⟨K,hK,hF⟩ := h
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
  refine ⟨?_,?_,leibniz F,2*|B|,by positivity,?_⟩
  · intro U V
    funext i
    simp only [deriv,Pi.add_apply,add_mul,mul_add]; abel
  · intro c U
    funext i
    simp only [deriv,Pi.smul_apply,smul_mul_assoc,mul_smul_comm,smul_sub]
  · intro T i
    apply le_trans (norm_sub_le _ _)
    have hh : ‖F i‖ ≤ |B| := (hB _ (hF i)).trans (le_abs_self B)
    have hu := mul_le_mul_of_nonneg_right hh (norm_nonneg T)
    nlinarith [norm_mul_le T (F i),norm_mul_le (F i) T]

/-- A nonzero kernel class described before taking the quotient by inner
derivations. The implementing tensor is in the ambient module E. -/
def NonzeroKernel (C : Coeff ι (Op X)) (E : Submodule ℂ (ι → Op X)) :=
  ∃ d : Op X → ι → Op X, IsDerivation d ∧ (∀ T, d T ∈ C.M) ∧
    (¬ ∃ G ∈ C.M, d = deriv G) ∧ ∃ F ∈ E, d = deriv F

theorem kernel_of_outer {C : Coeff ι (Op X)} {F : ι → Op X}
    (h : Outer C F) (hk : RelCompact F)
    (E : Submodule ℂ (ι → Op X)) (hF : F ∈ E) :
    NonzeroKernel C E := by
  refine ⟨deriv F,bounded_derivation F hk,h.1,?_,F,hF,rfl⟩
  rintro ⟨G,hG,e⟩
  exact h.2 ⟨G,hG,congrFun e⟩

end Hardy
