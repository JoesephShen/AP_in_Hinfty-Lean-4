import Hardy.Application

noncomputable section
namespace Hardy
open Filter Topology
variable {Q Ω σ : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]

/-- At each finite torus it suffices to compare elementary tensors.
The quotient test is derived below, without continuity on the quotient
of any individual coordinate of the diagonal. -/
structure Pairings (L : RawLevels Q Ω σ) where
  proj_sub : ∀ u v, L.proj (u-v) = L.proj u - L.proj v
  repr : ∀ q : Q, ∀ ε : ℝ, 0 < ε → ∃ r : L.reps, L.proj r = q ∧
    ∀ w, ‖r.val w‖ ≤ ‖q‖ + ε
  d : ℕ → L.reps →ₗ[ℂ] ℂ
  q : ℕ → ℕ → L.reps →ₗ[ℂ] ℂ
  shortD : ∀ k (u : L.reps) (r : ℝ), 0 ≤ r → (∀ w, ‖u.val w‖ ≤ r) → ‖d k u‖ ≤ r
  shortQ : ∀ k a (u : L.reps) (r : ℝ), 0 ≤ r → (∀ w, ‖u.val w‖ ≤ r) → ‖q k a u‖ ≤ r
  descent : ∀ u, L.proj u = 0 → Tendsto (fun k => d k u) atTop (𝓝 0)
  levels : ∀ n, ∃ u, L.proj u = L.avg n ∧ ∀ k, n < k → d k u = 1
  atoms : Set (↥L.reps)
  dense : ∀ u : L.reps, ∀ ε : ℝ, 0 < ε → ∃ v ∈ Submodule.span ℂ atoms,
    ∀ w, ‖u.val w-v.val w‖ ≤ ε
  convolution : ∀ u ∈ atoms, ∀ k, Tendsto (fun a => q k a u) atTop (𝓝 (d k u))

namespace Pairings
variable {L : RawLevels Q Ω σ} (P : Pairings L)

theorem tail (u v : L.reps) (ε : ℝ) (h : dist (L.proj u) (L.proj v) < ε) :
    ∀ᶠ k in atTop, dist (P.d k u) (P.d k v) < ε := by
  rw [dist_eq_norm,← P.proj_sub] at h
  let δ := (ε - ‖L.proj (u-v)‖)/3
  have hp : 0 < δ := by unfold δ; linarith
  obtain ⟨r,hr,hb⟩ := P.repr (L.proj (u-v)) δ hp
  have hz : L.proj (u-v-r) = 0 := by rw [P.proj_sub,hr,sub_self]
  filter_upwards [Metric.tendsto_nhds.mp (P.descent _ hz) δ hp] with k hk
  rw [dist_zero_right,map_sub,map_sub] at hk
  rw [dist_eq_norm]
  have hs := P.shortD k r _ (add_nonneg (norm_nonneg _) hp.le) hb
  have he := norm_sub_le (P.d k u - P.d k v) (P.d k r)
  have ht := norm_add_le (P.d k u - P.d k v - P.d k r) (P.d k r)
  rw [sub_add_cancel] at ht
  unfold δ at *
  linarith

theorem fejer (u : L.reps) (k : ℕ) :
    Tendsto (fun a => P.q k a u) atTop (𝓝 (P.d k u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε/3 := by positivity
  obtain ⟨v,hv,h⟩ := P.dense u _ hp
  have lim : Tendsto (fun a => P.q k a v) atTop (𝓝 (P.d k v)) := by
    clear h
    induction hv using Submodule.span_induction with
    | mem g hg => exact P.convolution g hg k
    | zero => simp
    | add x y _ _ hx hy => simpa using hx.add hy
    | smul a x _ hx => simpa using hx.const_smul a
  filter_upwards [Metric.tendsto_nhds.mp lim _ hp] with a ha
  have hq := P.shortQ k a (u-v) _ hp.le h
  have hd := P.shortD k (u-v) _ hp.le h
  rw [map_sub,← dist_eq_norm] at hq hd
  rw [dist_comm] at hd
  linarith [dist_triangle (P.q k a u) (P.q k a v) (P.d k v),
    dist_triangle (P.q k a u) (P.d k v) (P.d k u)]

def data : FourierData L where
  repr := P.repr
  diagonal u k := P.d k u
  finiteDiag n := by
    obtain ⟨u,hu,h⟩ := P.levels n
    exact ⟨u,hu,tendsto_const_nhds.congr' ((eventually_gt_atTop n).mono fun k hk =>
      (h k hk).symm)⟩
  tail := P.tail
  restricted u k a := P.q k a u
  fejer := P.fejer

end Pairings

/-- The harmonic identity requires no estimate beyond convergence of
the three families of averages. -/
theorem harmonic {p l r : ℕ → Q} {x y z : Q}
    (hp : Tendsto p atTop (𝓝 x)) (hl : Tendsto l atTop (𝓝 y))
    (hr : Tendsto r atTop (𝓝 z)) (h : ∀ n, p (n+1) = (1/2 : ℝ) • (l n + r n)) :
    x = (1/2 : ℝ) • (y+z) := by
  exact tendsto_nhds_unique_of_eventuallyEq (hp.comp (tendsto_add_atTop_nat 1))
    ((hl.add hr).const_smul (1/2 : ℝ)) (Eventually.of_forall h)

end Hardy
