import Hardy.Blend
noncomputable section
namespace Hardy
open Filter Topology

abbrev UnitZ := {z : ℂ // ‖z‖ = 1}
def Small {I : Type} (u : I → ℂ) (r : ℝ) := ∀ i, ‖u i‖ ≤ r
axiom extend_limit : ∃ l : (ℕ → ℂ) →ₗ[ℂ] ℂ,
    (∀ x r, 0 ≤ r → Small x r → ‖l x‖ ≤ r) ∧
    ∀ x c, Tendsto x atTop (𝓝 c) → l x = c

def radius (k : ℕ) : ℝ := 1 - scale k
theorem radius_mem (k : ℕ) : radius k ∈ Set.Ico (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (scale_le k),sub_lt_self _ (scale_pos k)⟩
theorem radius_limit : Tendsto radius atTop (𝓝 1) := by
  unfold radius
  simpa only [sub_zero] using scale_zero.const_sub (1:ℝ)
def rz (k : ℕ) (z : UnitZ) : disc :=
  ⟨(radius k : ℂ)*z.val,by
    simp [disc,norm_mul,z.property,Real.norm_of_nonneg (radius_mem k).1,(radius_mem k).2]⟩

/-- Positive normalized Fejér integrals on the unit circle.
The last field is Cauchy's theorem for a positive power against
a trigonometric polynomial of smaller degree. -/
structure CircleMeans (ζ : ℂ) where
  L : ℕ → (UnitZ → ℂ) →ₗ[ℂ] ℂ
  R : ℕ → (UnitZ → ℝ) → ℝ
  short : ∀ n f s, 0 ≤ s → Small f s → ‖L n f‖ ≤ s
  mass : ∀ n, L n 1 = 1
  dom : ∀ n f G, Continuous G → (∀ z, ‖f z‖ ≤ G z) → ‖L n f‖ ≤ R n G
  approx : ∀ G, ContinuousOn G closedDisc →
    Tendsto (fun n => R n (fun z => G z.val)) atTop (𝓝 (G ζ))
  radial : ∀ n G, ContinuousOn G closedDisc → ∀ r : ℕ → ℝ,
    (∀ k, r k ∈ Set.Ico (0:ℝ) 1) → Tendsto r atTop (𝓝 1) →
    Tendsto (fun k => R n (fun z => G ((r k : ℂ)*z.val))) atTop (𝓝 (R n (fun z => G z.val)))
  support : ∀ (n : ℕ) (j : ℤ), (n:ℤ) < |j| → L n (fun z => z.val^j) = 0
  cauchy : ∀ (n : ℕ) (j : ℤ), (n:ℤ) < j → ∀ r : ℝ, r ∈ Set.Ico (0:ℝ) 1 →
    ∀ g : ℂ → ℂ, DifferentiableOn ℂ g disc →
      L n (fun z => z.val^j * g ((r:ℂ)*z.val)) = 0

axiom fejer_integrals (ζ : ℂ) (h : ‖ζ‖ = 1) : Nonempty (CircleMeans ζ)

structure LimitMean where
  l : (ℕ → ℂ) →ₗ[ℂ] ℂ
  short : ∀ x r, 0 ≤ r → Small x r → ‖l x‖ ≤ r
  agree : ∀ x c, Tendsto x atTop (𝓝 c) → l x = c

theorem LimitMean.major (P : LimitMean) (u : ℕ → ℂ) (b : ℕ → ℝ) (s : ℝ)
    (h : ∀ k, ‖u k‖ ≤ b k) (ht : Tendsto b atTop (𝓝 s)) : ‖P.l u‖ ≤ s := by
  by_contra! hlt
  obtain ⟨r,hr,hr'⟩ := exists_between hlt
  let v := fun k => if b k < r then u k else 0
  have he : P.l (u-v) = 0 := by
    apply P.agree
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (gt_mem_nhds hr)] with k hk
    simp [v,hk]
  rw [map_sub] at he
  have hs : 0 ≤ s := ge_of_tendsto ht (Eventually.of_forall fun k => (norm_nonneg _).trans (h k))
  apply (not_le.mpr hr')
  rw [sub_eq_zero.mp he]
  apply P.short _ _ (hs.trans hr.le)
  intro k
  dsimp only [v]
  split
  · exact (h k).trans (by exact le_of_lt (by assumption))
  · simpa using hs.trans hr.le

namespace CircleMeans
variable {ζ : ℂ} (M : CircleMeans ζ)
def atRadius (m n k : ℕ) : (disc → ℂ) →ₗ[ℂ] ℂ :=
  (M.L n).comp ({ 
    toFun f z := z.val^(-(m:ℤ)) * f (rz k z)
    map_add' := by intros; funext; exact mul_add _ _ _
    map_smul' := by
      intro c f
      funext z
      exact mul_left_comm (z.val^(-(m:ℤ))) c (f (rz k z)) } : (disc → ℂ) →ₗ[ℂ] (UnitZ → ℂ))

def modulated (P : LimitMean) (m n : ℕ) : (disc → ℂ) →ₗ[ℂ] ℂ :=
  P.l.comp (LinearMap.pi (M.atRadius m n))

theorem monomial (m n k j : ℕ) :
    M.atRadius m n k (fun z => z.val^j) =
      (radius k : ℂ)^j * M.L n (fun z => z.val^((j:ℤ)-m)) := by
  rw [← smul_eq_mul,← map_smul]
  change M.L n (fun z => z.val^(-(m:ℤ)) * ((radius k : ℂ)*z.val)^j) = _
  congr 1
  funext z
  have h : z.val ≠ 0 := norm_ne_zero_iff.mp (by rw [z.property]; simp)
  rw [Pi.smul_apply,smul_eq_mul,sub_eq_add_neg,zpow_add₀ h,zpow_natCast,mul_pow]
  ring

theorem flat (m n k : ℕ) (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g disc) :
    M.atRadius m n k (fun z => z.val^(m+(n+1)) * g z.val) = 0 := by
  let j := m+(n+1)
  have he := M.cauchy n ((j:ℤ)-m) (by unfold j; omega) _ (radius_mem k) _ hg
  have h : M.atRadius m n k (fun z => z.val^j * g z.val) =
      (radius k : ℂ)^j • M.L n (fun z => z.val^((j:ℤ)-m) * g ((radius k:ℂ)*z.val)) := by
    rw [← map_smul]
    change M.L n (fun z => z.val^(-(m:ℤ)) * (((radius k : ℂ)*z.val)^j *
      g ((radius k:ℂ)*z.val))) = _
    congr 1
    funext z
    have hz : z.val ≠ 0 := norm_ne_zero_iff.mp (by rw [z.property]; simp)
    rw [Pi.smul_apply,smul_eq_mul,sub_eq_add_neg,zpow_add₀ hz,zpow_natCast,mul_pow]
    ring
  exact h.trans (by rw [he,smul_zero])
end CircleMeans
end Hardy
