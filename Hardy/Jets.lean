import Hardy.Radial
noncomputable section
namespace Hardy
open Filter Topology

abbrev Weight := (disc → ℂ) →ₗ[ℂ] ℂ
def mon (n : ℕ) (z : disc) := z.val ^ n
def UnitAnalytic (g : ℂ → ℂ) := DifferentiableOn ℂ g disc ∧ ∀ z ∈ disc, ‖g z‖ ≤ 1

structure Jet (m d : ℕ) where
  w : Weight
  pos : 0 < d
  short : ∀ f (r : ℝ), 0 ≤ r → (∀ z, ‖f z‖ ≤ r) → ‖w f‖ ≤ r
  center : w (mon m) = 1
  gap : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g disc →
    w (fun z => z.val^(m+d) * g z.val) = 0

/-- Classical normalized Fejér means centered at zeta. The modulated
functional is extended by Hahn–Banach to bounded functions, then
algebraically to all functions. Majorization only concerns analytic data. -/
structure FejerCircle (ζ : ℂ) where
  mean : ℕ → (ℂ → ℝ) → ℝ
  approx : ∀ G, ContinuousOn G closedDisc → Tendsto (fun n => mean n G) atTop (𝓝 (G ζ))
  jet : ∀ m n, Jet m (n+1)
  band : ∀ m n j, j+(n+1) ≤ m ∨ m+(n+1) ≤ j → (jet m n).w (mon j) = 0
  majorize : ∀ m n (f : ℂ → ℂ) (G : ℂ → ℝ), DifferentiableOn ℂ f disc →
    ContinuousOn G closedDisc → (∀ z ∈ disc, ‖f z‖ ≤ G z) →
    ‖(jet m n).w (fun z => f z.val)‖ ≤ mean n G

theorem circle_fejer (ζ : ℂ) (hζ : ‖ζ‖ = 1) : Nonempty (FejerCircle ζ) := by
  obtain ⟨M⟩ := fejer_integrals ζ hζ
  obtain ⟨l,hb,hl⟩ := extend_limit
  let P : LimitMean := ⟨l,hb,hl⟩
  have bound (z : UnitZ) (m : ℕ) (u : ℂ) :
      ‖z.val^(-(m:ℤ)) * u‖ = ‖u‖ := by rw [norm_mul,norm_zpow,z.property,one_zpow,one_mul]
  have centered (m n : ℕ) : M.modulated P m n (mon m) = 1 := by
    apply P.agree
    have hh : Tendsto (fun k => (radius k : ℂ)^m) atTop (𝓝 1) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp radius_limit).pow m
    apply hh.congr'
    refine Eventually.of_forall fun k => ?_
    change (radius k : ℂ)^m = M.atRadius m n k (fun z => z.val^m)
    rw [M.monomial,sub_self]
    simp only [zpow_zero]
    rw [show (fun _ : UnitZ => (1:ℂ)) = 1 from rfl,M.mass,mul_one]
  let J (m n : ℕ) : Jet m (n+1) := {
    w := M.modulated P m n
    pos := Nat.succ_pos _
    center := centered m n
    short := by
      intro f r hr hf
      apply P.short _ _ hr
      intro k
      apply M.short _ _ _ hr
      intro z
      exact (bound z m (f (rz k z))).le.trans (hf _)
    gap := by
      intro g hg
      apply P.agree
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun k => (M.flat m n k g hg).symm }
  refine ⟨⟨fun n G => M.R n (fun z => G z.val),M.approx,J,?_,?_⟩⟩
  · intro m n j hj
    apply P.agree
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun k => ?_
    change 0 = M.atRadius m n k (fun z => z.val^j)
    rw [M.monomial,M.support _ _ (by have := le_abs_self ((j:ℤ)-m); have := neg_le_abs ((j:ℤ)-m); omega),mul_zero]
  · intro m n f G _ hG h
    apply P.major _ _ _ _ (M.radial n G hG radius radius_mem radius_limit)
    intro k
    apply M.dom
    · apply hG.comp_continuous (continuous_const.mul continuous_subtype_val)
      intro z
      exact Metric.ball_subset_closedBall (rz k z).property
    intro z
    exact (bound z m (f (rz k z).val)).le.trans (h _ (rz k z).property)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Taylor quotient dual probes in supremum form. Functions g range
over the analytic unit ball. The support cutoff is m+d-1. -/
structure Core (M : TaylorModel X) where
  mult : ∀ f g : Hinf, M.R.s (M.R.p (M.R.s f * M.R.s g)) = M.R.s f * M.R.s g
  probes : ∀ (m d : ℕ → ℕ) (J : ∀ k, Jet (m k) (d k)),
    ∃ x : ℕ → X, (∀ k, ‖x k‖ = 1) ∧
      (∀ φ : DualX X, Tendsto (fun k => φ (x k)) atTop (𝓝 0)) ∧
      ∀ k (f : Hinf), IsLUB {r : ℝ | ∃ g, UnitAnalytic g ∧
        r = ‖(J k).w (fun z => f.val z * g z.val)‖} ‖M.R.s f (x k)‖

/-- The Taylor quotient dual, in the annihilator model. The number n
is the first discarded degree. -/
def JetDual (n : ℕ) (μ : Weight) :=
  (∀ f (s : ℝ), 0 ≤ s → (∀ z, ‖f z‖ ≤ s) → ‖μ f‖ ≤ s) ∧
  ∀ g : ℂ → ℂ, DifferentiableOn ℂ g disc →
    μ (fun z => z.val^n * g z.val) = 0

def dualNorm (μ : Weight) (r : ℝ) :=
  IsLUB {s : ℝ | ∃ g, UnitAnalytic g ∧ s = ‖μ (fun z => g z.val)‖} r

/-- The isometric annihilator model of the dual of H∞/zⁿH∞. -/
def TaylorDual (n : ℕ) : Submodule ℂ (DualX Hinf) where
  carrier := {u | ∀ f g : Hinf, (∀ z : disc, f.val z = z.val^n * g.val z) → u f = 0}
  zero_mem' := by intros f g _; rfl
  add_mem' ha hb := by
    intro f g h
    simp [ha f g h,hb f g h]
  smul_mem' a _ hu := by
    intro f g h
    simp [hu f g h]

/-- LS 6.2, (6.4), 6.3, 6.7(G4), in the quotient dual model.
Only the action on a block and the isometry are imported. -/
structure Blocks (M : TaylorModel X) where
  mult : ∀ f g : Hinf, M.R.s (M.R.p (M.R.s f * M.R.s g)) = M.R.s f * M.R.s g
  late : ∀ r k : ℕ, ∃ j : TaylorDual (r+1) →ₗᵢ[ℂ] X,
    (∀ u, M.P k (j u) = 0) ∧
    ∀ (u v : TaylorDual (r+1)) (f : Hinf),
      (∀ g : Hinf, v.val g = u.val (M.R.p (M.R.s f * M.R.s g))) → M.R.s f (j u) = j v

axiom liu_shen_blocks : ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y),
  CompleteSpace Y ∧ Nontrivial Y ∧ ∃ M : TaylorModel Y, Nonempty (Blocks M)

def asHardy (g : ℂ → ℂ) (h : UnitAnalytic g) : Hinf := by
  let u := BoundedContinuousFunction.ofNormedAddCommGroup (fun z : disc => g z.val)
    (continuousOn_iff_continuous_restrict.mp h.1.continuousOn) 1 (fun z => h.2 _ z.property)
  refine ⟨u,h.1.congr ?_⟩
  intro z hz
  simp only [extend,dif_pos hz]
  rfl

theorem dual_sup (u : DualX Hinf) (b : (ℂ → ℂ) → ℂ)
    (e : ∀ g h, u (asHardy g h) = b g) :
    IsLUB {s : ℝ | ∃ g, UnitAnalytic g ∧ s = ‖b g‖} ‖u‖ := by
  constructor
  · rintro _ ⟨g,hg,rfl⟩
    rw [← e g hg]
    have hn : ‖asHardy g hg‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_le zero_le_one).mpr (fun z => hg.2 _ z.property)
    exact (u.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hn)
  · intro s hs
    have h0 := hs (show ‖b (fun _ => 0)‖ ∈ {r : ℝ | ∃ g, UnitAnalytic g ∧ r = ‖b g‖} from
      ⟨_,⟨differentiableOn_const _,by simp⟩,rfl⟩)
    apply ContinuousLinearMap.opNorm_le_of_unit_norm ((norm_nonneg _).trans h0)
    intro f hf
    let g := extend disc f.val
    have hg : UnitAnalytic g := by
      refine ⟨f.property,fun z hz => ?_⟩
      simp only [g,extend,dif_pos hz]
      exact (f.val.norm_coe_le_norm _).trans hf.le
    have he : asHardy g hg = f := by
      apply Subtype.ext
      ext z
      change g z.val = f.val z
      simp [g,extend,z.property]
    exact hs ⟨g,hg,by rw [← e g hg,he]⟩

def restrictJet {n : ℕ} {μ : Weight} (h : JetDual n μ) (b : disc → ℂ)
    (a : ℂ → ℂ) (ha : DifferentiableOn ℂ a disc) (hb : ∀ z, b z = a z.val)
    (C : ℝ) (hc : 0 ≤ C) (bound : ∀ z, ‖b z‖ ≤ C) : TaylorDual n := by
  let l : Hinf →ₗ[ℂ] ℂ := {
    toFun f := μ (fun z => b z * f.val z)
    map_add' := by
      intro f g
      rw [← map_add]
      congr 1
      funext z
      exact mul_add _ _ _
    map_smul' := by
      intro c f
      simp only [RingHom.id_apply,← map_smul]
      congr 1
      funext z
      exact mul_left_comm _ _ _ }
  have hl (f : Hinf) : ‖l f‖ ≤ C * ‖f‖ := by
    apply h.1 _ _ (mul_nonneg hc (norm_nonneg _))
    intro z
    rw [norm_mul]
    exact mul_le_mul (bound z) (f.val.norm_coe_le_norm _) (norm_nonneg _) hc
  refine ⟨l.mkContinuous C hl,?_⟩
  intro f g he
  have eq : (fun z : disc => b z * f.val z) =
      fun z : disc => z.val^n * (a z.val * extend disc g.val z.val) := by
    funext z
    rw [he,hb,mul_left_comm]
    simp [extend,z.property]
  change μ (fun z => b z * f.val z) = 0
  rw [eq]
  exact h.2 _ (ha.mul g.property)

theorem block_orbit {M : TaylorModel X} (B : Blocks M) {n : ℕ} (hn : 0 < n)
    (k : ℕ) {μ : Weight} (h : JetDual n μ) :
    ∃ x : X, M.P k x = 0 ∧ dualNorm μ ‖x‖ ∧
    ∀ f : Hinf, IsLUB {r : ℝ | ∃ g, UnitAnalytic g ∧
      r = ‖μ (fun z => f.val z * g z.val)‖} ‖M.R.s f x‖ := by
  cases n with
  | zero => omega
  | succ r =>
    obtain ⟨j,hj,act⟩ := B.late r k
    let u := restrictJet h (fun _ => 1) (fun _ => 1) (differentiableOn_const _) (fun _ => rfl)
      1 zero_le_one (by simp)
    have eu (g : Hinf) : u.val g = μ (fun z => g.val z) := by
      change μ (fun z => 1 * g.val z) = _
      simp
    refine ⟨j u,hj _,?_,?_⟩
    · rw [j.norm_map]
      exact dual_sup u.val (fun g => μ (fun z => g z.val)) (fun g hg => eu (asHardy g hg))
    intro f
    let v := restrictJet h (fun z => f.val z) (extend disc f.val) f.property
      (by intro z; simp [extend,z.property]) ‖f‖ (norm_nonneg _) (fun z => f.val.norm_coe_le_norm z)
    have he (g : Hinf) : v.val g = u.val (M.R.p (M.R.s f * M.R.s g)) := by
      rw [eu]
      change μ (fun z => f.val z * g.val z) = _
      congr 1
      funext z
      rw [M.R.product,M.R.left,M.R.left]
    rw [act u v f he,j.norm_map]
    exact dual_sup v.val (fun g => μ (fun z => f.val z * g z.val)) (fun _ _ => rfl)
theorem jet_norm {m d : ℕ} (J : Jet m d) : dualNorm J.w 1 := by
  constructor
  · rintro _ ⟨g,hg,rfl⟩
    exact J.short _ _ zero_le_one fun z => hg.2 z z.property
  · intro r hr
    apply le_trans _ (hr (show ‖J.w (mon m)‖ ∈ {s : ℝ | ∃ g, UnitAnalytic g ∧
      s = ‖J.w (fun z => g z.val)‖} from ?_))
    · simp [J.center]
    · refine ⟨fun z => z^m,⟨differentiableOn_pow _,fun z hz => ?_⟩,rfl⟩
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (show ‖z‖ < 1 by simpa [disc] using hz).le

theorem Blocks.core {M : TaylorModel X} (B : Blocks M) : Core M where
  mult := B.mult
  probes m d J := by
    choose x h using fun k => block_orbit B (show 0 < m k + d k by have := (J k).pos; omega)
      k (μ := (J k).w) ⟨(J k).short,(J k).gap⟩
    have hx (k : ℕ) : ‖x k‖ = 1 := (h k).2.1.unique (jet_norm (J k))
    refine ⟨x,hx,?_,fun k => (h k).2.2⟩
    intro φ
    apply squeeze_zero_norm (fun k => ?_) (show Tendsto
      (fun k => ‖φ - adj (M.P k) φ‖) atTop (𝓝 0) by
        simpa using ((tendsto_const_nhds (x := φ)).sub (M.shrinking φ)).norm)
    have hh := (φ - adj (M.P k) φ).le_opNorm (x k)
    change ‖φ (x k) - φ (M.P k (x k))‖ ≤ _ at hh
    rw [show M.P k (x k) = 0 from (h k).1,map_zero,sub_zero,hx,mul_one] at hh
    exact hh

theorem liu_shen_core : ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y),
    CompleteSpace Y ∧ Nontrivial Y ∧ ∃ M : TaylorModel Y, Nonempty (Core M) := by
  obtain ⟨Y,g,v,c,n,M,⟨B⟩⟩ := liu_shen_blocks
  exact ⟨Y,g,v,c,n,M,⟨B.core⟩⟩

def major (k : ℕ) (z : ℂ) := 2 * ‖1-window k z‖
theorem major_cont (k : ℕ) : ContinuousOn (major k) closedDisc :=
  continuousOn_const.mul (continuousOn_const.sub (window_regular k).continuousOn).norm

structure Localizer where
  ζ : ℕ → ℂ
  unit : ∀ k, ‖ζ k‖ = 1
  F : ∀ k, FejerCircle (ζ k)
  n : ℕ → ℕ
  close : ∀ k, (F k).mean (n k) (major k) ≤ 13 * scale k

theorem localizer_exists : Nonempty Localizer := by
  choose z hz hb using window_peak
  let F := fun k => (circle_fejer _ (hz k)).some
  have ha (k : ℕ) : ∃ n, (F k).mean n (major k) ≤ 13 * scale k := by
    have hh := (F k).approx _ (major_cont k)
    obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hh _ (scale_pos k)).exists
    rw [Real.dist_eq] at hn
    unfold major at *
    exact ⟨n,by linarith [(abs_lt.mp hn).2,hb k]⟩
  choose n hn using ha
  exact ⟨⟨z,hz,F,n,hn⟩⟩

namespace Localizer
variable (A : Localizer)
def d (k : ℕ) := A.n k + 1
def m (D : ℕ → ℕ) (k : ℕ) := A.d k * D k
def J (D : ℕ → ℕ) (k : ℕ) : Jet (A.m D k) (A.d k) :=
  (A.F k).jet (A.m D k) (A.n k)

structure Orbit (R : Representation X) (D : ℕ → ℕ) where
  W : WindowTest R
  weight : ∀ k, W.weight k = (A.J D k).w
  sup : ∀ k (f : Hinf) (r : ℝ), (∀ g, UnitAnalytic g →
    ‖(A.J D k).w (fun z => f.val z * g z.val)‖ ≤ r) → ‖R.s f (W.x k)‖ ≤ r

theorem orbit_exists {M : TaylorModel X} (C : Core M) (D : ℕ → ℕ) :
    Nonempty (A.Orbit M.R D) := by
  obtain ⟨x,hx,hw,h⟩ := C.probes (A.m D) A.d (A.J D)
  have hp (k : ℕ) (f : Hinf) :
      ‖(A.J D k).w (fun z => f.val z)‖ ≤ ‖M.R.s f (x k)‖ := by
    apply (h k f).1
    exact ⟨fun _ => 1,⟨differentiableOn_const _,fun _ _ => by simp⟩,by simp⟩
  refine ⟨⟨⟨x,hx,hw,fun k => (A.J D k).w,fun k => (A.J D k).short,hp⟩,
    fun k => rfl,?_⟩⟩
  intro k f r hr
  apply (h k f).2
  rintro _ ⟨g,hg,rfl⟩
  exact hr g hg

theorem band (D : ℕ → ℕ) (k j : ℕ) :
    (A.J D k).w (mon (A.d k * j)) = if j = D k then 1 else 0 := by
  split
  next h => rw [h]; exact (A.J D k).center
  next h =>
    apply (A.F k).band
    rcases lt_or_gt_of_ne h with h | h
    · left
      simpa only [Nat.mul_add,Nat.mul_one,d,m] using
        Nat.mul_le_mul_left (A.d k) (show j+1 ≤ D k from h)
    · right
      simpa only [Nat.mul_add,Nat.mul_one,d,m] using
        Nat.mul_le_mul_left (A.d k) (show D k+1 ≤ j from h)

variable {A} {R : Representation X} {D : ℕ → ℕ} (O : A.Orbit R D)

theorem Orbit.error {b : ℕ → Hinf} (hb : ∀ i, ‖b i‖ ≤ 1)
    {f : Hinf} (h : Glued (fun i => extend disc (b i).val) f) :
    Tendsto (fun k => R.s (f-b k) (O.W.x k)) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun k => O.sup k _ (13 * scale k) ?_)
    (by simpa using scale_zero.const_mul 13)
  intro g hg
  have hn (i : ℕ) (z : ℂ) (hz : z ∈ disc) :
      ‖extend disc (b i).val z‖ ≤ 1 := by
    simp only [extend,dif_pos hz]
    exact ((b i).val.norm_coe_le_norm _).trans (hb i)
  let H := fun z => extend disc (f-b k).val z * g z
  have hd : DifferentiableOn ℂ H disc :=
    (show DifferentiableOn ℂ (extend disc (f-b k).val) disc from (f-b k).property).mul hg.1
  have he (z : ℂ) (hz : z ∈ disc) : ‖H z‖ ≤ major k z := by
    have hu := glued_error h hn k ⟨z,hz⟩
    unfold H
    rw [norm_mul]
    apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (hg.2 z hz))
    simpa [extend,hz,major] using hu
  have hh := ((A.F k).majorize (A.m D k) (A.n k) H _ hd (major_cont k) he).trans (A.close k)
  have e : (fun z : disc => H z.val) = fun z : disc => (f-b k).val z * g z.val := by
    funext z; simp [H,extend,z.property]
  rw [e] at hh
  exact hh

theorem Orbit.gap (k : ℕ) (f : Hinf) (b : ℂ → ℂ)
    (hb : DifferentiableOn ℂ b disc)
    (h : ∀ z : disc, f.val z = z.val^(A.m D k + A.d k) * b z.val) :
    R.s f (O.W.x k) = 0 := by
  apply norm_le_zero_iff.mp
  apply O.sup
  intro g hg
  have e : (fun z : disc => f.val z * g z.val) =
      fun z : disc => z.val^(A.m D k + A.d k) * (b z.val * g z.val) := by
    funext z; rw [h,mul_assoc]
  rw [e,(A.J D k).gap (fun z => b z * g z) (hb.mul hg.1),norm_zero]

end Localizer
end Hardy
