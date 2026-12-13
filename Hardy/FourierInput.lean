import Hardy.Cylinders
noncomputable section
namespace Hardy
open Filter Topology
abbrev Form (I : Type) := (I → ℂ) →ₗ[ℂ] ℂ
def Contractive {I : Type} (l : Form I) :=
  ∀ f r, 0 ≤ r → Small f r → ‖l f‖ ≤ r

/-- Circle Haar integral extended from continuous functions by Hahn–Banach.
The displayed rule is just orthogonality of two characters. -/
axiom circle_haar : ∃ l : Form UnitZ, Contractive l ∧
  ∀ i j : ℤ, l (fun z => z.val^i * z.val^(-j)) = if i = j then 1 else 0

def character (x : ℕ → UnitZ) : Freq → ℂ
  | [] => 1
  | i::v => (x v.length).val^i * character x v

def regular {I : Type} (S : Set I) (f : Cube I → ℂ) :=
  Limited f ∧ Measurable f ∧ Depends S f

/-- Standard product Fejér theorem on finitely many circle coordinates.
Frequencies are in decreasing priority, with any fixed ordering of ties.
c and r are the weighted Fourier coefficients at i and -i. Outside the
finite coordinate set all functions under consideration are constant in
each omitted variable. Integrals may be extended to all scalar functions
by norm-preserving extension on bounded functions and algebraic extension. -/
structure FejerBox {I : Type} (S : Set I) (t : I → ℝ) where
  dim : ℕ
  grid : ℕ → Finset Freq
  size : ∀ a i, i ∈ grid a → i.length = dim
  digit : ∀ a i, i ∈ grid a → ∀ j ∈ i, |j| ≤ (a:ℤ)
  coeff : Freq → Form (Cube I)
  mirror : Freq → Form (Cube I)
  weight : ℕ → Freq → ℂ
  cap : ∀ a i, ‖weight a i‖ ≤ 1
  approx : ∀ i, Tendsto (fun a => weight a i) atTop (𝓝 1)
  outside : ∀ a i, i ∉ grid a → weight a i • coeff i = 0
  shortCoeff : ∀ i, Contractive (coeff i)
  /- Coordinate form of Fubini: a function independent of coordinate v,
  multiplied by its nth character, has only frequency n in v. -/
  freq : Freq → I → ℤ
  sorted : ∀ a i, i ∈ grid a → ∀ v ∈ S, (∀ w ∈ S, t v ≤ t w → w ≠ v → freq i w = 0) →
    freq i v ≠ 0 → leading i = freq i v
  coordinate : ∀ a i, i ∈ grid a → ∀ v ∈ S, ∀ n : ℕ, ∀ f, regular S f →
    (∀ x y : Cube I, (∀ w, w ≠ v → x w = y w) → f x = f y) →
    (coeff i (fun x => f x * (x v).val^n) ≠ 0 → freq i v = n) ∧
    (mirror i (fun x => f x * (x v).val^n) ≠ 0 → freq i v = -(n:ℤ))
  integral : Form (Cube I)
  bound : Contractive integral
  mass : integral 1 = 1
  /- Ordinary bilinear Parseval equality, with zero padding off the frequency lattice. -/
  plancherel : ∀ f g, regular S f → regular S g →
    HasSum (fun i => coeff i f * mirror i g) (integral (f*g)) ∧
      Summable (fun i => ‖coeff i f * mirror i g‖)
  /- Evaluation of a convolution at any point, in both index conventions. -/
  conv : ℕ → (ℕ → UnitZ) → Form (Cube I)
  contraction : ∀ a x, Contractive (conv a x)
  expansion : ∀ a x f, regular S f →
    conv a x f = ∑ i ∈ grid a, (weight a i • coeff i) f * character x i
  reverse : ∀ a x f, regular S f →
    conv a x f = ∑ i ∈ grid a, (weight a i • mirror i) f * (character x i)⁻¹

axiom finite_fejer {I : Type} (S : Set I) (h : S.Finite) (t : I → ℝ) :
  Nonempty (FejerBox S t)

theorem series_limit {J : Type} (u : ℕ → J → ℂ) (v : J → ℂ)
    (hn : Summable (fun i => ‖v i‖)) (lim : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (v i)))
    (hb : ∀ n i, ‖u n i‖ ≤ ‖v i‖) :
    Tendsto (fun n => ∑' i, u n i) atTop (𝓝 (∑' i, v i)) := by
  classical
  have hs := hn.of_norm
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨s,h⟩ := (Metric.tendsto_nhds.mp hn.hasSum _ (show 0 < ε/3 by positivity)).exists
  have ht : ∑' i : (sᶜ : Set J), ‖v i‖ < ε/3 := by
    have eq := hn.sum_add_tsum_compl (s := s)
    rw [dist_comm,Real.dist_eq,← eq,add_sub_cancel_left] at h
    exact (le_abs_self _).trans_lt h
  have hh : Tendsto (fun n => ∑ i ∈ s, u n i) atTop (𝓝 (∑ i ∈ s, v i)) :=
    tendsto_finsetSum _ (fun i _ => lim i)
  filter_upwards [Metric.tendsto_nhds.mp hh _ (show 0 < ε/3 by positivity)] with n en
  have hun : Summable (fun i => ‖u n i‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hb n) hn
  have hu := hun.of_norm
  have h1 := (norm_tsum_le_tsum_norm (hun.subtype (fun i => i ∉ s))).trans
    ((hun.subtype (fun i => i ∉ s)).tsum_le_tsum (fun i => hb n i) (hn.subtype _))
  have h2 := norm_tsum_le_tsum_norm (hn.subtype (fun i => i ∉ s))
  rw [dist_eq_norm,← hu.sum_add_tsum_compl (s := s),← hs.sum_add_tsum_compl (s := s),add_sub_add_comm]
  rw [dist_eq_norm] at en
  exact (norm_add_le _ _).trans_lt (by
    apply lt_of_le_of_lt (add_le_add le_rfl (norm_sub_le _ _))
    exact (add_lt_add en (add_lt_add (h1.trans_lt ht) (h2.trans_lt ht))).trans_le (by linarith))

namespace FejerBox
variable {I : Type} {S : Set I} {t : I → ℝ} (B : FejerBox S t)

def c (a : ℕ) (i : Freq) := B.weight a i • B.coeff i
def r (a : ℕ) (i : Freq) := B.weight a i • B.mirror i

theorem short (a : ℕ) (i : Freq) (_ : i ∈ B.grid a) : Contractive (B.c a i) := by
  intro f s hs h
  rw [c,LinearMap.smul_apply,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (B.cap a i)).trans (B.shortCoeff i f s hs h)

theorem parseval (f g : Cube I → ℂ) (hf : regular S f) (hg : regular S g) :
    Tendsto (fun a => ∑ i ∈ B.grid a, B.c a i f * B.r a i g) atTop (𝓝 (B.integral (f*g))) := by
  let u := fun a i => B.c a i f * B.r a i g
  let v := fun i => B.coeff i f * B.mirror i g
  obtain ⟨h,hab⟩ := B.plancherel f g hf hg
  have limit (i : Freq) : Tendsto (fun a => u a i) atTop (𝓝 (v i)) := by
    simpa [u,v,c,r,smul_eq_mul] using
      ((B.approx i).mul_const (B.coeff i f)).mul ((B.approx i).mul_const (B.mirror i g))
  have hb (a : ℕ) (i : Freq) : ‖u a i‖ ≤ ‖v i‖ := by
    simp only [u,v,c,r,LinearMap.smul_apply,norm_mul,norm_smul]
    exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (B.cap a i))
      (mul_le_of_le_one_left (norm_nonneg _) (B.cap a i)) (by positivity) (norm_nonneg _)
  have ht := series_limit u v hab limit hb
  rw [← h.tsum_eq]
  apply ht.congr'
  refine Eventually.of_forall fun a => tsum_eq_sum (s := B.grid a) ?_
  intro i hi
  unfold u c
  rw [B.outside a i hi,LinearMap.zero_apply,zero_mul]

theorem coord (a : ℕ) (i : Freq) (hi : i ∈ B.grid a) (v : I) (hv : v ∈ S)
    (n : ℕ) (f : Cube I → ℂ) (hf : regular S f)
    (he : ∀ x y : Cube I, (∀ w, w ≠ v → x w = y w) → f x = f y) :
    (B.c a i (fun x => f x * (x v).val^n) ≠ 0 → B.freq i v = n) ∧
    (B.r a i (fun x => f x * (x v).val^n) ≠ 0 → B.freq i v = -(n:ℤ)) := by
  obtain ⟨hl,hr⟩ := B.coordinate a i hi v hv n f hf he
  constructor
  · intro hn
    exact hl (fun e => hn (by simp [c,e]))
  · intro hn
    exact hr (fun e => hn (by simp [r,e]))

theorem shift_sign (a : ℕ) (i : Freq) (hi : i ∈ B.grid a)
    (v : I) (hv : v ∈ S) (n : ℕ) (hn : 0 < n) (f : Cube I → ℂ) (hf : regular S f)
    (he : Depends {w | t w < t v} f) :
    (B.c a i (fun x => f x * (x v).val^n) ≠ 0 → 0 < leading i) ∧
    (B.r a i (fun x => f x * (x v).val^n) ≠ 0 → leading i < 0) := by
  have ht := B.coord a i hi v hv n f hf (fun x y h =>
    he x y fun w hw => h w (fun e => (ne_of_lt (show t w < t v from hw)) (congrArg t e)))
  let g := fun x : Cube I => f x * (x v).val^n
  have hg : regular S g := by
    obtain ⟨r,hr,hb⟩ := hf.1
    refine ⟨⟨r,hr,fun x => ?_⟩,hf.2.1.mul ((measurable_pi_apply v).subtype_val.pow_const n),?_⟩
    · simpa [g,norm_mul,(x v).property] using hb x
    · intro x y e
      simp only [g,hf.2.2 x y e,e v hv]
  have hw (w : I) (h : w ∈ S) (hle : t v ≤ t w) (hne : w ≠ v) :
      (B.c a i g ≠ 0 → B.freq i w = 0) ∧ (B.r a i g ≠ 0 → B.freq i w = 0) := by
    have H := B.coord a i hi w h 0 g hg (by
      intro x y e
      have hh := he x y fun b hb => e b (by
        intro eq
        subst b
        exact (not_lt.mpr hle) hb)
      simp only [g,hh,e v hne.symm])
    simpa using H
  constructor
  · intro h
    have e := ht.1 h
    rw [B.sorted a i hi v hv (fun w h' l ne => (hw w h' l ne).1 h) (by omega),e]
    omega
  · intro h
    have e := ht.2 h
    rw [B.sorted a i hi v hv (fun w h' l ne => (hw w h' l ne).2 h) (by omega),e]
    omega
end FejerBox
end Hardy
