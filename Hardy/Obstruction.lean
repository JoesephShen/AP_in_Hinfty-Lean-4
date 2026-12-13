import Hardy.Approximation

noncomputable section
namespace Hardy

variable {ι E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

def RelCompact (f : ι → E) := ∃ K : Set E, IsCompact K ∧ ∀ i, f i ∈ K

/-- Injective tensors viewed on the dual unit ball of the second factor.
The hypotheses on M express only elementary tensor inclusion and uniform closure. -/
structure Coeff (ι B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] where
  Z : Submodule ℂ (ι → ℂ)
  M : Submodule ℂ (ι → B)
  simple : ∀ (v : B) (g : ι → ℂ), g ∈ Z → (fun i => g i • v) ∈ M
  closed : ∀ f : ι → B, (∀ ε : ℝ, 0 < ε → ∃ g ∈ M, ∀ i, ‖g i - f i‖ < ε) → f ∈ M
  slice : ∀ f ∈ M, ∀ φ : B →L[ℂ] ℂ, (fun i => φ (f i)) ∈ Z

def Cycle (C : Coeff ι B) (f : ι → E) :=
  ∀ φ : E →L[ℂ] ℂ, (fun i => φ (f i)) ∈ C.Z

theorem Cycle.map {C : Coeff ι B} {f : ι → E} (h : Cycle C f)
    (p : E →L[ℂ] B) : Cycle C (fun i => p (f i)) :=
  fun φ => h (φ.comp p)

theorem exact_of_AP (C : Coeff ι B) (f : ι → E) (p : E →L[ℂ] B)
    (h : AP E) (hk : RelCompact f) (hc : Cycle C f) : (fun i => p (f i)) ∈ C.M := by
  obtain ⟨K,hK,hm⟩ := hk
  apply C.closed
  intro ε he
  obtain ⟨n,T,⟨φ,v,hT⟩,ht⟩ := h K hK (ε/(‖p‖+1)) (by positivity)
  refine ⟨fun i => p (T (f i)), ?_, fun i => ?_⟩
  · have eq : (fun i => p (T (f i))) = ∑ j, (fun i => φ j (f i) • p (v j)) := by
      funext i; simp [hT, map_sum, Finset.sum_apply]
    rw [eq]
    exact C.M.sum_mem fun j _ => C.simple _ _ (hc (φ j))
  · rw [← map_sub]
    have hh := (lt_div_iff₀ (by positivity : 0 < ‖p‖+1)).mp (ht (f i) (hm i))
    nlinarith [p.le_opNorm (T (f i)-f i), norm_nonneg (T (f i)-f i)]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
abbrev Op (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] := X →L[ℂ] X

def deriv (F : ι → Op X) (T : Op X) (i : ι) := T * F i - F i * T

theorem leibniz (F : ι → Op X) (S T : Op X) (i : ι) :
    deriv F (S*T) i = S * deriv F T i + deriv F S i * T := by
  simp only [deriv, mul_sub, sub_mul, mul_assoc]
  abel

theorem deriv_mem (C : Coeff ι (Op X)) (F : ι → Op X)
    (h : Cycle C F) (hk : RelCompact F) (T : Op X)
    (hp : AP E) (k : Op X →L[ℂ] E) (j : E →L[ℂ] Op X)
    (hcomm : ∀ U, j (k U) = T*U-U*T) : deriv F T ∈ C.M := by
  obtain ⟨K,hK,hm⟩ := hk
  have hc : Cycle C (fun i => k (F i)) := fun φ => h (φ.comp k)
  have he : deriv F T = fun i => j (k (F i)) := by funext i; exact (hcomm _).symm
  rw [he]
  exact exact_of_AP C _ j hp ⟨_,hK.image k.continuous,fun i => ⟨_,hm i,rfl⟩⟩ hc

/-- Pointwise form of the rank-one estimate in Lemma 1. -/
theorem rank_test (U : Op X) (x : X) (l : X →L[ℂ] ℂ)
    (hx : ‖x‖ = 1) (hl : ‖l‖ = 1) (hn : l x = 1)
    (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ T : Op X, ‖T*U-U*T‖ ≤ r * ‖T‖) :
    ‖U - l (U x) • (1 : Op X)‖ ≤ r := by
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro y
  let T := l.smulRight y
  have ht : ‖T‖ = ‖y‖ := by simp [T,ContinuousLinearMap.norm_smulRight_apply,hl]
  have eq : (U - l (U x) • (1 : Op X)) y = -((T*U-U*T) x) := by
    simp [T, ContinuousLinearMap.mul_apply, hn]
  rw [eq, norm_neg]
  apply le_trans ((T*U-U*T).le_opNorm x)
  rw [hx,mul_one,← ht]
  exact h T

theorem distance_test (C : Coeff ι (Op X)) (F : ι → Op X)
    (hc : Cycle C F) (x : X) (l : X →L[ℂ] ℂ)
    (hx : ‖x‖ = 1) (hl : ‖l‖ = 1) (hn : l x = 1)
    (G : ι → Op X) (hg : G ∈ C.M) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ T i, ‖deriv F T i - deriv G T i‖ ≤ r * ‖T‖) :
    ∃ H ∈ C.M, ∀ i, ‖F i-H i‖ ≤ r := by
  let ξ := l.comp ((ContinuousLinearMap.apply ℂ X) x)
  have hz : (fun i => ξ (F i-G i)) ∈ C.Z := by
    simpa only [map_sub,Pi.sub_def] using C.Z.sub_mem (hc ξ) (C.slice G hg ξ)
  refine ⟨_,C.M.add_mem hg (C.simple (1 : Op X) _ hz), fun i => ?_⟩
  rw [Pi.add_apply, ← sub_sub]
  apply rank_test (F i-G i) x l hx hl hn r hr
  intro T
  have he : T*(F i-G i)-(F i-G i)*T = deriv F T i - deriv G T i := by
    simp only [deriv,mul_sub,sub_mul]; abel
  rw [he]
  exact h T i

def Outer (C : Coeff ι (Op X)) (F : ι → Op X) :=
  (∀ T, deriv F T ∈ C.M) ∧ ¬ ∃ G ∈ C.M, ∀ T, deriv F T = deriv G T

end Hardy
