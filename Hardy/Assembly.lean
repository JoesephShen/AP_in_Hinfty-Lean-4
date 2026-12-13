import Hardy.Jets
noncomputable section
namespace Hardy
open Filter Topology
variable {I : Type} {E : Submodule ℂ (I → ℂ)}

structure BlockFamily (E : Submodule ℂ (I → ℂ)) where
  B : ℕ → E →ₗ[ℂ] Hinf
  bounded : ∀ u : E, ∃ r : ℝ, 0 ≤ r ∧ Small u.val r
  short : ∀ k (u : E) (r : ℝ), 0 ≤ r → Small u.val r → ‖B k u‖ ≤ r

namespace BlockFamily
variable (B : BlockFamily E)

def series (u : E) (i : ℕ) := extend disc (B.B i u).val

theorem exists_glue (u : E) {r : ℝ} (hr : 0 ≤ r) (hu : Small u.val r) :
    ∃ f : Hinf, ‖f‖ ≤ r ∧ Glued (B.series u) f := by
  apply glue _ _ hr (fun i => (B.B i u).property)
  intro i z hz
  simp only [series,extend,dif_pos hz]
  exact ((B.B i u).val.norm_coe_le_norm _).trans (B.short i u r hr hu)

theorem glue_any (u : E) : ∃ f : Hinf, Glued (B.series u) f := by
  obtain ⟨r,hr,h⟩ := B.bounded u
  obtain ⟨f,_,hf⟩ := B.exists_glue u hr h
  exact ⟨f,hf⟩

def join (u : E) := (B.glue_any u).choose

theorem join_sum (u : E) (z : disc) :
    HasSum (fun i => window i z.val * (B.B i u).val z) ((B.join u).val z) := by
  simpa only [series,extend,dif_pos z.property,Subtype.coe_eta,join] using
    (B.glue_any u).choose_spec z

def map : E →ₗ[ℂ] Hinf where
  toFun := B.join
  map_add' := by
    intro u v
    apply Subtype.ext
    ext z
    apply (B.join_sum (u+v) z).unique
    simpa [mul_add] using (B.join_sum u z).add (B.join_sum v z)
  map_smul' := by
    intro c u
    apply Subtype.ext
    ext z
    apply (B.join_sum (c • u) z).unique
    simpa [mul_left_comm] using (B.join_sum u z).mul_left c

theorem contract (u : E) (r : ℝ) (hr : 0 ≤ r) (hu : Small u.val r) :
    ‖B.map u‖ ≤ r := by
  obtain ⟨f,hf,h⟩ := B.exists_glue u hr hu
  have he : B.map u = f := by
    apply Subtype.ext
    ext z
    exact ((B.glue_any u).choose_spec z).unique (h z)
  rw [he]; exact hf

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : Localizer} {R : Representation X} {D : ℕ → ℕ} (O : A.Orbit R D)

theorem local_error (u : E) (hu : Small u.val 1) :
    Tendsto (fun k => R.s (B.map u - B.B k u) (O.W.x k)) atTop (𝓝 0) :=
  O.error (fun i => B.short i u 1 zero_le_one hu) (B.glue_any u).choose_spec

theorem positive_image (u : E) (hu : Small u.val 1)
    (h : ∀ᶠ k in atTop, ∃ b : ℂ → ℂ, DifferentiableOn ℂ b disc ∧
      ∀ z : disc, (B.B k u).val z = z.val^(A.m D k + A.d k) * b z.val) :
    R.s (B.map u) ∈ orbitIdeal O.W.x := by
  apply (B.local_error O u hu).congr'
  filter_upwards [h] with k hk
  obtain ⟨b,hb,hb'⟩ := hk
  rw [map_sub,ContinuousLinearMap.sub_apply,O.gap k _ b hb hb',sub_zero]

end BlockFamily

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : Localizer} {R : Representation X} {D : ℕ → ℕ} (O : A.Orbit R D)

theorem extract_constant (k : ℕ) (u v : Hinf) (c : ℕ → ℂ) (n : ℕ)
    (he : ∀ z : disc, u.val z * v.val z =
      ∑ j ∈ Finset.range n, c j * z.val^(A.d k * j)) (hn : D k < n) :
    productTest O.W k u v = c (D k) := by
  have eq : (fun z : disc => u.val z * v.val z) =
      ∑ j ∈ Finset.range n, c j • mon (A.d k * j) := by
    funext z; simp [he,Finset.sum_apply,mon]
  rw [productTest,eq,O.weight,map_sum]
  simp [map_smul,A.band,hn]
end Hardy
