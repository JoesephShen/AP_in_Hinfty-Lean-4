import Hardy.Atoms

noncomputable section
namespace Hardy

variable {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem rank_add {n m : ℕ} {S T : Op X} (hs : RankLE X n S) (ht : RankLE X m T) :
    RankLE X (n+m) (S+T) := by
  obtain ⟨φ,u,h⟩ := hs
  obtain ⟨ψ,v,k⟩ := ht
  refine ⟨Fin.append φ ψ, Fin.append u v,fun x => ?_⟩
  rw [Fin.sum_univ_add]
  simp [h,k]

theorem approx_component (j : X →L[ℂ] E) (p : E →L[ℂ] X) (h : AP E)
    (K : Set X) (hk : IsCompact K) (ε : ℝ) (he : 0 < ε) :
    ∃ (n : ℕ) (T : Op X), RankLE X n T ∧ ∀ x ∈ K, ‖T x - p (j x)‖ < ε := by
  obtain ⟨n,T,hr,ht⟩ := h _ (hk.image j.continuous) (ε/(‖p‖+1)) (by positivity)
  refine ⟨n,_,compress hr j p,fun x hx => ?_⟩
  have hh := (lt_div_iff₀ (by positivity : 0 < ‖p‖+1)).mp (ht (j x) ⟨x,hx,rfl⟩)
  change ‖p (T (j x)) - p (j x)‖ < ε
  rw [← map_sub]
  nlinarith [p.le_opNorm (T (j x)-j x),norm_nonneg (T (j x)-j x)]

theorem ap_sum (j : X →L[ℂ] E) (p : E →L[ℂ] X) (k : X →L[ℂ] F) (q : F →L[ℂ] X)
    (split : ∀ x, p (j x) + q (k x) = x) (h : AP E) (g : AP F) : AP X := by
  intro K hk ε he
  obtain ⟨n,S,hs,hS⟩ := approx_component j p h K hk _ (half_pos he)
  obtain ⟨m,T,ht,hT⟩ := approx_component k q g K hk _ (half_pos he)
  refine ⟨n+m,S+T,rank_add hs ht,fun x hx => ?_⟩
  have eq : (S+T) x - x = (S x-p (j x)) + (T x-q (k x)) := by
    rw [← add_sub_add_comm,split]; rfl
  rw [eq]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith [hS x hx,hT x hx])

theorem TaylorModel.equiv_ap [CompleteSpace X] (M : TaylorModel X) :
    AP (Op X) ↔ AP Hinf := by
  refine ⟨fun h => h.retract M.R.s M.R.p M.R.left,fun h => ?_⟩
  apply ap_sum M.R.p M.R.s M.R.retractK M.R.p.ker.subtypeL _ h M.ap_kernel
  intro U
  change M.R.s (M.R.p U) + (U - M.R.s (M.R.p U)) = U
  abel

theorem exact_at_middle [CompleteSpace X] (M : TaylorModel X)
    (h : AP (Op X) ∨ AP Hinf) (x : ℕ → X) (F : Tests X → Op X)
    (hf : RelCompact F) (hc : Cycle (boundaries x) F) : F ∈ (boundaries x).M := by
  have ha := h.elim id M.equiv_ap.mpr
  exact exact_of_AP _ F (ContinuousLinearMap.id ℂ (Op X)) ha hf hc

/-- Uniform limits of finite-rank tensors have relatively compact image
on the dual ball of the second factor. -/
axiom tensor_range [CompleteSpace E] (F : Tests X → E)
    (h : F ∈ uclose (elementary E (LinearMap.range evaluation))) : RelCompact F

/-- Lemma 1, using all admissible upper bounds in place of infima.
For each candidate inner derivation the same radius works downstairs. -/
theorem lemma_one [CompleteSpace X] [Nontrivial X] (M : TaylorModel X)
    (x : ℕ → X) (F : Tests X → Op X) (hF : F ∈ ambientT X)
    (hc : Cycle (boundaries x) F) :
    ((AP (Op X) ∨ AP Hinf) → F ∈ (boundaries x).M) ∧
    IsDerivation (deriv F) ∧ (∀ T, deriv F T ∈ (boundaries x).M) ∧
    (∀ G ∈ (boundaries x).M, ∀ r : ℝ, 0 ≤ r →
      (∀ T i, ‖deriv F T i - deriv G T i‖ ≤ r * ‖T‖) →
      ∃ H ∈ (boundaries x).M, ∀ i, ‖F i-H i‖ ≤ r) := by
  have hf := tensor_range F hF
  obtain ⟨S,_,_⟩ := M.has_split
  refine ⟨fun h => exact_at_middle M h x F hf hc, bounded_derivation F hf, ?_, ?_⟩
  · intro T
    obtain ⟨k,j,hj⟩ := S.comm T
    exact deriv_mem _ F hc hf T S.apK k j hj
  · exact distance_test _ F hc S.x S.l S.unit_x S.unit_l S.pair

end Hardy
