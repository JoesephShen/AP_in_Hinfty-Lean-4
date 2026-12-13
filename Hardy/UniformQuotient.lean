import Hardy.Past
noncomputable section
namespace Hardy
open Filter Topology
variable {I Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]

def ShortForm {V : Functions I} (f : V →ₗ[ℂ] ℂ) :=
  ∀ (u : V) (r : ℝ), 0 ≤ r → Small u.val r → ‖f u‖ ≤ r

structure UniformQuotient (V W : Functions I) (Q : Type)
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] where
  p : V →ₗ[ℂ] Q
  ker : ∀ u, p u = 0 ↔ u.val ∈ W
  short : ∀ u r, 0 ≤ r → Small u.val r → ‖p u‖ ≤ r
  repr : ∀ q : Q, ∀ ε : ℝ, 0 < ε → ∃ r : V, p r = q ∧ Small r.val (‖q‖+ε)
  descent : ∀ f : V →ₗ[ℂ] ℂ, ShortForm f → (∀ u, u.val ∈ W → f u = 0) →
    ∃ g : Q →L[ℂ] ℂ, (∀ q, ‖g q‖ ≤ ‖q‖) ∧ ∀ u, g (p u) = f u

/-- Banach quotient theorem for uniformly closed subspaces of bounded functions. -/
axiom uniform_quotient (V W : Functions I) (hV : UniformClosed V) (hb : Bdd V)
    (hW : UniformClosed W) (hin : W ≤ V) :
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℂ B),
      CompleteSpace B ∧ Nonempty (UniformQuotient V W B)

variable {E Y Z : Functions I}
def pureSet (E Y Z : Functions I) : Set (↥(box E Y)) :=
  {u | ∃ f : E, ∃ g : Y, Small f.val 1 ∧ Small g.val 1 ∧ g.val ∈ Z ∧ u.val = rect f.val g.val}

theorem normalize_function (h : Bdd E) (f : I → ℂ) (hf : f ∈ E) :
    ∃ (a : ℂ) (g : E), Small g.val 1 ∧ f = a • g.val := by
  obtain ⟨r,hr,hb⟩ := h _ hf
  let c : ℂ := ↑(r+1)
  have hc : ‖c‖ = r+1 := by unfold c; rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hp := show 0 < ‖c‖ by rw [hc]; positivity
  refine ⟨c,⟨_,E.smul_mem c⁻¹ hf⟩,fun i => ?_,?_⟩
  · change ‖c⁻¹ • f i‖ ≤ 1
    rw [norm_smul,norm_inv,inv_mul_le_iff₀ hp,hc]
    linarith [hb i]
  · exact (smul_inv_smul₀ (norm_pos_iff.mp hp) f).symm

theorem pure_dense (he : Bdd E) (hz : Bdd Z) (hy : Z ≤ Y)
    (u : box E Y) (hu : u.val ∈ box E Z)
    (ε : ℝ) (hε : 0 < ε) : ∃ v ∈ Submodule.span ℂ (pureSet E Y Z),
      ∀ w, ‖u.val w-v.val w‖ ≤ ε := by
  let J := (box E Y).subtype
  have hh : Submodule.span ℂ (rectangles E Z) ≤
      (Submodule.span ℂ (pureSet E Y Z)).map J := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,g,hg,rfl⟩
    obtain ⟨a,r,hr,rfl⟩ := normalize_function he _ hf
    obtain ⟨b,s,hs,rfl⟩ := normalize_function hz _ hg
    let v : box E Y := ⟨_,rect_mem r.property (hy s.property)⟩
    have hv : v ∈ pureSet E Y Z := ⟨r,⟨_,hy s.property⟩,hr,hs,s.property,rfl⟩
    refine ⟨(a*b) • v,Submodule.smul_mem _ _ (Submodule.subset_span hv),?_⟩
    change (a*b) • rect r.val s.val = _
    funext w
    simp [rect]; ring
  obtain ⟨g,hg,h⟩ := hu ε hε
  obtain ⟨v,hv,rfl⟩ := hh hg
  exact ⟨v,hv,fun w => by rw [norm_sub_rev]; exact (h w).le⟩

theorem vanishing_on_closure {V : Functions I} (d : ℕ → V →ₗ[ℂ] ℂ)
    (hd : ∀ k, ShortForm (d k)) (A : Set (↥V))
    (h : ∀ v ∈ A, Tendsto (fun k => d k v) atTop (𝓝 0))
    (u : V) (hu : ∀ ε : ℝ, 0 < ε → ∃ v ∈ Submodule.span ℂ A,
      ∀ w, ‖u.val w-v.val w‖ ≤ ε) : Tendsto (fun k => d k u) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨v,hv,ha⟩ := hu _ (half_pos he)
  have lim : Tendsto (fun k => d k v) atTop (𝓝 0) := by
    clear ha
    induction hv using Submodule.span_induction with
    | mem g hg => exact h g hg
    | zero => simp
    | add f g _ _ hf hg => simpa using hf.add hg
    | smul a f _ hf => simpa using hf.const_smul a
  filter_upwards [Metric.tendsto_nhds.mp lim _ (half_pos he)] with k hk
  have hh := hd k (u-v) _ (half_pos he).le ha
  rw [map_sub,← dist_eq_norm] at hh
  linarith [dist_triangle (d k u) (d k v) 0]

theorem UniformQuotient.limit_form {V W : Functions I} (D : UniformQuotient V W Q)
    (d : ℕ → V →ₗ[ℂ] ℂ) (hd : ∀ k, ShortForm (d k))
    (hz : ∀ u, u.val ∈ W → Tendsto (fun k => d k u) atTop (𝓝 0)) :
    ∃ g : Q →L[ℂ] ℂ, (∀ q, ‖g q‖ ≤ ‖q‖) ∧
      ∀ u c, Tendsto (fun k => d k u) atTop (𝓝 c) → g (D.p u) = c := by
  obtain ⟨l,hl,he⟩ := extend_limit
  let f := l.comp (LinearMap.pi d)
  have h : ShortForm f := fun u r hr hu => hl _ r hr (fun k => hd k u r hr hu)
  obtain ⟨g,hg,hh⟩ := D.descent f h (fun u hu => he _ _ (hz u hu))
  exact ⟨g,hg,fun u c hlim => (hh u).trans (he _ c hlim)⟩
end Hardy
