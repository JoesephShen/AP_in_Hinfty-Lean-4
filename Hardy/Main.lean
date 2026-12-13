import Hardy.Transfer
import Hardy.Hochschild
import Hardy.Correction
import Hardy.Taylor

noncomputable section
namespace Hardy
open Filter Topology
variable {ι Q Ω σ X K : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  (S : Split X K) (L : RawLevels Q Ω σ)

/-- Source-side hypotheses, including the quotient approximation and the
finite-dimensional Fejér pairing before the diagonal choice. -/
structure FourierData where
  repr : ∀ q : Q, ∀ ε : ℝ, 0 < ε → ∃ r : L.reps, L.proj r = q ∧
    ∀ w, ‖r.val w‖ ≤ ‖q‖ + ε
  diagonal : L.reps → ℕ → ℂ
  finiteDiag : ∀ n, ∃ u, L.proj u = L.avg n ∧
    Tendsto (diagonal u) atTop (𝓝 1)
  tail : ∀ u v ε, dist (L.proj u) (L.proj v) < ε →
    ∀ᶠ k in atTop, dist (diagonal u k) (diagonal v k) < ε
  restricted : L.reps → ℕ → ℕ → ℂ
  fejer : ∀ u k, Tendsto (restricted u k) atTop (𝓝 (diagonal u k))

theorem diagonal_limit (P : FourierData L) (u : L.reps)
    (hu : Tendsto L.avg atTop (𝓝 (L.proj u))) :
    Tendsto (P.diagonal u) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hh := half_pos he
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hu _ hh).exists
  obtain ⟨v,hv,ht⟩ := P.finiteDiag n
  have h : dist (L.proj u) (L.proj v) < ε/2 := by rw [hv,dist_comm]; exact hn
  filter_upwards [P.tail u v _ h,Metric.tendsto_nhds.mp ht _ hh] with k hk h1
  linarith [dist_triangle (P.diagonal u k) (P.diagonal v k) 1]

/-- Analytic realization after selecting the degrees a. Each test is used
only on the ambient submodule, where 'short' controls its norm. -/
structure FourierLift (P : FourierData L) (a : ℕ → ℕ) where
  C : Coeff ι (Op X)
  ambient : Submodule ℂ (ι → Op X)
  incl : C.M ≤ ambient
  lift : L.reps →ₗ[ℂ] (ι → Hinf)
  belongs : ∀ u, (fun i => S.s (lift u i)) ∈ ambient
  compact : ∀ u, RelCompact (lift u)
  contract : ∀ u (r : ℝ), 0 ≤ r → (∀ w, ‖u.val w‖ ≤ r) → ∀ i, ‖S.s (lift u i)‖ ≤ r
  congr : ∀ u v, L.proj u = L.proj v → (fun i => S.s (lift u i) - S.s (lift v i)) ∈ C.M
  annihilator : Set ι
  slice_test : ∀ (u : L.reps) (φ : Hinf →L[ℂ] ℂ),
    (∀ i ∈ annihilator, φ (lift u i) = 0) → (fun i => φ (lift u i)) ∈ C.Z
  -- Scalar probes on the source slice quotient separate these images.
  read : ∀ i ∈ annihilator, ∀ u, (∀ x, L.slice x (L.proj u) = 0) → lift u i = 0
  test : ℕ → (ι → Op X) →ₗ[ℂ] ℂ
  short : ∀ k f, f ∈ ambient → ∀ r : ℝ, 0 ≤ r → (∀ i, ‖f i‖ ≤ r) → ‖test k f‖ ≤ r
  finiteM : Set (ι → Op X)
  elemMem : ∀ g ∈ finiteM, g ∈ ambient
  denseM : ∀ g ∈ C.M, ∀ ε : ℝ, 0 < ε → ∃ v ∈ finiteM, ∀ i, ‖g i-v i‖ ≤ ε
  elemKill : ∀ g ∈ finiteM, Tendsto (fun k => test k g) atTop (𝓝 0)
  finiteR : Set (↥L.reps)
  denseR : ∀ u : L.reps, ∀ ε : ℝ, 0 < ε → ∃ v ∈ finiteR, ∀ w, ‖u.val w-v.val w‖ ≤ ε
  restriction : ∀ u v : L.reps, ∀ r : ℝ, 0 ≤ r → (∀ w, ‖u.val w-v.val w‖ ≤ r) →
    ∀ k, dist (P.restricted u k (a k)) (P.restricted v k (a k)) ≤ r
  elemCompare : ∀ u ∈ finiteR, Tendsto (fun k => test k (fun i => S.s (lift u i)) -
                 P.restricted u k (a k)) atTop (𝓝 0)

variable {S L} {P : FourierData L} {a : ℕ → ℕ}

theorem FourierLift.kill (D : FourierLift (ι := ι) S L P a)
    (g : ι → Op X) (hg : g ∈ D.C.M) : Tendsto (fun k => D.test k g) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨v,hv,h⟩ := D.denseM g hg _ (half_pos he)
  filter_upwards [Metric.tendsto_nhds.mp (D.elemKill v hv) _ (half_pos he)] with k hk
  have hd := D.short k (g-v) (D.ambient.sub_mem (D.incl hg) (D.elemMem _ hv))
    (ε/2) (half_pos he).le h
  rw [map_sub,← dist_eq_norm] at hd
  linarith [dist_triangle (D.test k g) (D.test k v) 0]

theorem FourierLift.compare (D : FourierLift (ι := ι) S L P a) (u : L.reps) :
    Tendsto (fun k => D.test k (fun i => S.s (D.lift u i)) -
                 P.restricted u k (a k)) atTop (𝓝 0) := by
  let F : L.reps → ι → Op X := fun r i => S.s (D.lift r i)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε/3 := by positivity
  obtain ⟨v,hv,h⟩ := D.denseR u _ he'
  filter_upwards [Metric.tendsto_nhds.mp (D.elemCompare v hv) _ he'] with k hk
  have hr := D.contract (u-v) (ε/3) he'.le (fun w => h w)
  have hp : ∀ i, ‖(F u-F v) i‖ ≤ ε/3 := by
    intro i
    simpa [F,map_sub] using hr i
  have h1 := D.short k (F u-F v) (D.ambient.sub_mem (D.belongs _) (D.belongs _))
    (ε/3) he'.le hp
  rw [map_sub,← dist_eq_norm] at h1
  have h2 := D.restriction u v (ε/3) he'.le h k
  rw [dist_zero_right,← dist_eq_norm] at hk ⊢
  change dist (D.test k (F u)) (P.restricted u k (a k)) < ε
  change dist (D.test k (F v)) (P.restricted v k (a k)) < ε/3 at hk
  rw [dist_comm] at h2
  have h3 := dist_triangle (D.test k (F u)) (D.test k (F v)) (P.restricted v k (a k))
  have h4 := dist_triangle (D.test k (F u)) (P.restricted v k (a k)) (P.restricted u k (a k))
  linarith

theorem norm_one (D : FourierLift (ι := ι) S L P a) (u : L.reps)
    (hu : ‖L.proj u‖ = 1) (ht : Tendsto (fun k => P.restricted u k (a k)) atTop (𝓝 1)) :
    UnitDistance D.C (fun i => S.s (D.lift u i)) := by
  let F := fun i => S.s (D.lift u i)
  have he : Tendsto (fun k => D.test k F) atTop (𝓝 1) := by
    simpa [F] using (D.compare u).add ht
  constructor
  · intro G hg r hr hb
    have hz : Tendsto (fun k => D.test k (F-G)) atTop (𝓝 1) := by
      simpa only [map_sub,sub_zero] using he.sub (D.kill _ hg)
    have h := le_of_tendsto hz.norm (Eventually.of_forall fun k =>
      D.short k _ (D.ambient.sub_mem (D.belongs u) (D.incl hg)) r hr hb)
    simpa using h
  · intro ε hε
    obtain ⟨v,hv,h⟩ := P.repr (L.proj u) ε hε
    refine ⟨_,D.congr u v hv.symm,fun i => ?_⟩
    rw [sub_sub_cancel]
    rw [hu] at h
    exact D.contract v _ (by positivity) h i

variable (S L) in
theorem conditional_main [CompleteSpace Q] (P : FourierData L)
    (data : ∀ a : ℕ → ℕ, FourierLift (ι := ι) S L P a) :
    (∃ (a : ℕ → ℕ) (F : ι → Op X), Cycle (data a).C F ∧
      UnitDistance (data a).C F ∧ NonzeroKernel (data a).C (data a).ambient) ∧
    ¬ AP Hinf ∧ ¬ AP (Op X) ∧ ¬ UAP DiscAlgebra := by
  obtain ⟨q,hq,h1,_,hz⟩ := L.levels.limit
  obtain ⟨u,hu,_⟩ := P.repr q 1 (by norm_num)
  have hd := diagonal_limit L P u (by rw [hu]; exact hq)
  obtain ⟨a,ha⟩ := choose_degrees (P.restricted u) (P.diagonal u) (P.fejer u) hd
  let D := data a
  have hc : Cycle D.C (D.lift u) := by
    intro φ
    apply D.slice_test
    intro i hi
    rw [D.read i hi u (by rw [hu]; exact hz),map_zero]
  have hn := norm_one D u (hu ▸ h1) ha
  obtain ⟨ho,hh⟩ := obstruction S D.C _ (D.compact u) hc hn
  have hk : RelCompact (fun i => S.s (D.lift u i)) := by
    obtain ⟨A,hA,h⟩ := D.compact u
    exact ⟨_,hA.image S.s.continuous,fun i => ⟨_,h i,rfl⟩⟩
  exact ⟨⟨a,_,hc.map S.s,hn,kernel_of_outer ho hk D.ambient (D.belongs u)⟩,hh⟩
end Hardy
