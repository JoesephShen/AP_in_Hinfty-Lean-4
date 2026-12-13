import Hardy.Slices
import Hardy.Code
import Hardy.TraceBound
noncomputable section
namespace Hardy
open Filter Topology Polynomial
variable {I Q σ : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    {L : RawLevels Q (I × I) σ} {P : Pairings L} {S : SourceTensor L P}

theorem polynomial_hol (p : ℂ[X]) (d : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ => p.eval (z^d)) disc := by
  simp only [Polynomial.eval_eq_sum_range]
  apply DifferentiableOn.fun_sum
  intro i _
  exact (differentiableOn_const _).mul ((differentiableOn_pow _).pow _)

def realize (f : ℂ → ℂ) (h : DifferentiableOn ℂ f disc)
    (r : ℝ) (hb : ∀ z ∈ disc, ‖f z‖ ≤ r) : Hinf := by
  let g := BoundedContinuousFunction.ofNormedAddCommGroup (fun z : disc => f z.val)
    (continuousOn_iff_continuous_restrict.mp h.continuousOn) r (fun z => hb _ z.property)
  refine ⟨g,?_⟩
  apply h.congr
  intro z hz
  simp only [extend,dif_pos hz]
  rfl

structure PolyFamily (E : Submodule ℂ (I → ℂ)) where
  p : ℕ → E →ₗ[ℂ] ℂ[X]
  bounded : ∀ u : E, ∃ r : ℝ, 0 ≤ r ∧ Small u.val r
  short : ∀ k (u : E) (r : ℝ), 0 ≤ r → Small u.val r → ∀ z : ℂ, ‖z‖ ≤ 1 →
    ‖(p k u).eval z‖ ≤ r

namespace PolyFamily
variable {E : Submodule ℂ (I → ℂ)} (B : PolyFamily E) (A : Localizer)

theorem unit_pow (z : ℂ) (hz : z ∈ disc) (d : ℕ) : ‖z ^ d‖ ≤ 1 := by
  have hh : ‖z‖ < 1 := by simpa [disc,Metric.mem_ball] using hz
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hh.le

def embed (k : ℕ) (u : E) : Hinf :=
  realize _ (polynomial_hol (B.p k u) (A.d k)) (B.bounded u).choose
    (fun z hz => B.short k u _ (B.bounded u).choose_spec.1 (B.bounded u).choose_spec.2
      _ (unit_pow z hz _))

def blocks : BlockFamily E where
  B k := {
    toFun := B.embed A k
    map_add' := by
      intro u v
      apply Subtype.ext
      ext z
      change (B.p k (u+v)).eval (z.val^A.d k) =
        (B.p k u).eval (z.val^A.d k) + (B.p k v).eval (z.val^A.d k)
      rw [map_add,eval_add]
    map_smul' := by
      intro c u
      apply Subtype.ext
      ext z
      change (B.p k (c • u)).eval (z.val^A.d k) = c * (B.p k u).eval (z.val^A.d k)
      rw [map_smul,← Polynomial.C_mul',eval_mul,eval_C] }
  bounded := B.bounded
  short k u r hr h := by
    change ‖(B.embed A k u).val‖ ≤ r
    apply (BoundedContinuousFunction.norm_le hr).mpr
    intro z
    exact B.short k u r hr h _ (unit_pow z.val z.property _)

theorem formula (k : ℕ) (u : E) (z : disc) :
    ((B.blocks A).B k u).val z = (B.p k u).eval (z.val^A.d k) := rfl
end PolyFamily

structure Spectrum (S : SourceTensor L P) (a : ℕ → ℕ) where
  D : ℕ → ℕ
  left : PolyFamily S.E
  right : PolyFamily S.Y
  positive : ∀ g ∈ S.pos, ∀ᶠ k in atTop, ∀ j ≤ D k, (right.p k g).coeff j = 0
  scalar : ∀ (u : L.reps) (f : S.E) (g : S.Y), (∀ x y, u.val (x,y) = f.val x * g.val y) →
    ∀ k, ((left.p k f)*(right.p k g)).coeff (D k) = P.q k (a k) u

namespace Spectrum
variable {a : ℕ → ℕ} (T : Spectrum S a) (A : Localizer)

def fourier : FourierBlocks S A a where
  D := T.D
  V := T.left.blocks A
  B := T.right.blocks A
  gap g hg := by
    filter_upwards [T.positive g hg] with k hk
    obtain ⟨b,hb⟩ := Polynomial.X_pow_dvd_iff.mpr
      (show ∀ j < T.D k + 1, (T.right.p k g).coeff j = 0 from fun j h => hk j (by omega))
    refine ⟨_,polynomial_hol b (A.d k),fun z => ?_⟩
    rw [PolyFamily.formula,hb,eval_mul,eval_pow,eval_X,← pow_mul,Nat.mul_add,Nat.mul_one]
    rfl
  coeff u f g h k := by
    let p := T.left.p k f * T.right.p k g
    let n := p.natDegree + T.D k + 1
    refine ⟨p.coeff,n,by unfold n; omega,T.scalar u f g h k,fun z => ?_⟩
    rw [PolyFamily.formula,PolyFamily.formula,← eval_mul]
    have hn : p.natDegree < n := by unfold n; omega
    simpa only [pow_mul] using Polynomial.eval_eq_sum_range' hn (z.val^A.d k)
end Spectrum

theorem reduction_to_source [CompleteSpace Q] (S : SourceTensor L P)
    (T : ∀ a, Spectrum S a) :
    (∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y)
       (M : TaylorModel Y) (A : Localizer) (a : ℕ → ℕ)
       (O : A.Orbit M.R (T a).D) (F : Tests Y → Op Y),
       Cycle (boundaries O.W.x) F ∧ UnitDistance (boundaries O.W.x) F ∧
       NonzeroKernel (boundaries O.W.x) (ambientT Y) ∧ ¬ AP (Op Y) ∧ ¬ traceExact M.R) ∧
    ¬ AP Hinf ∧ ¬ UAP DiscAlgebra := by
  obtain ⟨Y,g,v,c,n,M,⟨C⟩⟩ := liu_shen_core
  obtain ⟨A⟩ := localizer_exists
  let O := fun a => (A.orbit_exists C (T a).D).some
  obtain ⟨⟨a,F,hF,h1,hk⟩,hh,ho,hd⟩ :=
    main_reduction M L P (fun a => ((T a).fourier A).atoms C (O a))
  exact ⟨⟨Y,g,v,M,A,a,O a,F,hF,h1,hk,ho,fun h => hh (trace_reverse M.R h)⟩,hh,hd⟩
end Hardy
