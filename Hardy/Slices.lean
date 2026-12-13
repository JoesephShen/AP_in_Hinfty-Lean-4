import Hardy.Assembly
noncomputable section
namespace Hardy
open Filter Topology
variable {Q I σ X : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {L : RawLevels Q (I × I) σ} {P : Pairings L}

structure SourceTensor (L : RawLevels Q (I × I) σ) (P : Pairings L) where
  E : Submodule ℂ (I → ℂ)
  Y : Submodule ℂ (I → ℂ)
  closedE : UniformClosed E
  rows : ∀ (u : L.reps) (x : I), (fun y => u.val (x,y)) ∈ Y
  pos : Set (↥Y)
  pos_small : ∀ g ∈ pos, Small g.val 1
  positive : Set (↥L.reps)
  sub : positive ⊆ P.atoms
  denseZ : ∀ u, L.proj u = 0 → ∀ ε : ℝ, 0 < ε → ∃ v ∈ Submodule.span ℂ positive,
    ∀ w, ‖u.val w-v.val w‖ ≤ ε
  decompose : ∀ u ∈ P.atoms, ∃ (f : E) (g : Y), Small f.val 1 ∧ Small g.val 1 ∧
    (∀ x y, u.val (x,y) = f.val x * g.val y) ∧ (u ∈ positive → g ∈ pos)
  slices : ∀ (x : I) (ψ : Y →ₗ[ℂ] ℂ),
    (∀ (g : Y) (r : ℝ), 0 ≤ r → Small g.val r → ‖ψ g‖ ≤ r) →
    (∀ g ∈ pos, ψ g = 0) →
    ∃ j, ∀ u : L.reps, L.slice j (L.proj u) = ψ ⟨_,rows u x⟩

namespace SourceTensor
variable (S : SourceTensor L P)

def sectionAt (x : I) : L.reps →ₗ[ℂ] ↥S.Y where
  toFun u := ⟨_,S.rows u x⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def readback (ψ : S.Y →ₗ[ℂ] ℂ) : L.reps →ₗ[ℂ] (I → ℂ) where
  toFun u x := ψ (S.sectionAt x u)
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp

theorem on_atom (ψ : S.Y →ₗ[ℂ] ℂ) (u : L.reps) (f : S.E) (g : S.Y)
    (hu : ∀ x y, u.val (x,y) = f.val x * g.val y) :
    S.readback ψ u = ψ g • f.val := by
  funext x
  have e : S.sectionAt x u = f.val x • g := by
    apply Subtype.ext
    funext y
    exact hu x y
  change ψ (S.sectionAt x u) = ψ g * f.val x
  rw [e,map_smul,smul_eq_mul,mul_comm]

theorem readback_mem (ψ : S.Y →ₗ[ℂ] ℂ)
    (hψ : ∀ (g : S.Y) (r : ℝ), 0 ≤ r → Small g.val r → ‖ψ g‖ ≤ r)
    (u : L.reps) : S.readback ψ u ∈ S.E := by
  have ha : Submodule.span ℂ P.atoms ≤ S.E.comap (S.readback ψ) := by
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨f,g,_,_,he,_⟩ := S.decompose v hv
    change S.readback ψ v ∈ S.E
    rw [S.on_atom ψ v f g he]
    exact S.E.smul_mem _ f.property
  apply S.closedE
  intro ε he
  obtain ⟨v,hv,h⟩ := P.dense u _ (half_pos he)
  refine ⟨S.readback ψ v,ha hv,fun x => ?_⟩
  change ‖ψ (S.sectionAt x u) - ψ (S.sectionAt x v)‖ < _
  rw [← map_sub,← map_sub]
  exact lt_of_le_of_lt (hψ _ _ (half_pos he).le (fun y => h (x,y))) (half_lt_self he)

variable (R : Representation X) (B : BlockFamily S.Y)
def pull (i : Tests X) : S.Y →ₗ[ℂ] ℂ :=
  i.val.toLinearMap.comp (R.s.toLinearMap.comp B.map)

theorem pull_short (i : Tests X) (g : S.Y) (r : ℝ)
    (hr : 0 ≤ r) (hg : Small g.val r) : ‖S.pull R B i g‖ ≤ r := by
  apply le_trans (i.val.le_opNorm _)
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) i.property)
  exact (R.shortS _).trans (B.contract g r hr hg)

def selected (i : Tests X) : L.reps →ₗ[ℂ] ↥S.E :=
  (S.readback (S.pull R B i)).codRestrict S.E (S.readback_mem _ (S.pull_short R B i))

def lift (V : BlockFamily S.E) : L.reps →ₗ[ℂ] (Tests X → Hinf) :=
  LinearMap.pi fun i => V.map.comp (S.selected R B i)

theorem lift_simple (V : BlockFamily S.E) (u : L.reps) (f : S.E) (g : S.Y)
    (hu : ∀ x y, u.val (x,y) = f.val x * g.val y) :
    S.lift R B V u = fun i => evaluation (R.s (B.map g)) i • V.map f := by
  funext i
  have eq : S.selected R B i u = S.pull R B i g • f :=
    Subtype.ext (S.on_atom _ u f g hu)
  change V.map (S.selected R B i u) = _
  rw [eq,map_smul]
  rfl
end SourceTensor

structure FourierBlocks (S : SourceTensor L P) (A : Localizer) (a : ℕ → ℕ) where
  D : ℕ → ℕ
  V : BlockFamily S.E
  B : BlockFamily S.Y
  gap : ∀ g ∈ S.pos, ∀ᶠ k in atTop, ∃ b : ℂ → ℂ, DifferentiableOn ℂ b disc ∧
    ∀ z : disc, (B.B k g).val z = z.val^(A.m D k + A.d k) * b z.val
  coeff : ∀ (u : L.reps) (f : S.E) (g : S.Y),
    (∀ x y, u.val (x,y) = f.val x * g.val y) → ∀ k, ∃ (c : ℕ → ℂ) (n : ℕ),
      D k < n ∧ c (D k) = P.q k (a k) u ∧ ∀ z : disc,
      (V.B k f).val z * (B.B k g).val z = ∑ j ∈ Finset.range n, c j * z.val^(A.d k * j)

namespace FourierBlocks
variable {S : SourceTensor L P} {A : Localizer} {a : ℕ → ℕ}
    (T : FourierBlocks S A a) {M : TaylorModel X} (C : Core M)
    (O : A.Orbit M.R T.D)

def atoms (C : Core M) (O : A.Orbit M.R T.D) : Atoms M.R L P a where
  W := O.W
  lift := S.lift M.R T.B T.V
  contract u r hr h i := T.V.contract _ r hr (fun x =>
    S.pull_short M.R T.B i (S.sectionAt x u) _ hr (fun y => h (x,y)))
  row u i w := (S.selected M.R T.B i u).val w.1
  evaluate u i w hi := by
    obtain ⟨j,h⟩ := S.slices w.1 _ (S.pull_short M.R T.B i)
      (fun g hg => hi _ (T.B.positive_image O g (S.pos_small g hg) (T.gap g hg)))
    exact ⟨j,(h u).symm⟩
  row_bound u i r hr h := T.V.contract _ _ hr (fun x => h (x,x))
  positive := S.positive
  sub := S.sub
  denseZ := S.denseZ
  pure u hu := by
    obtain ⟨f,g,hf,hg,he,hp⟩ := S.decompose u hu
    refine ⟨T.V.map f,T.B.map g,fun k => T.V.B k f,fun k => T.B.B k g,
      S.lift_simple _ _ _ _ f g he,T.B.contract g _ zero_le_one hg,
      fun k => T.V.short k f _ zero_le_one hf,T.V.local_error O f hf,
      T.B.local_error O g hg,?_,?_⟩
    · intro h
      filter_upwards [T.gap g (hp h)] with k hk
      obtain ⟨b,hb,hb'⟩ := hk
      exact O.gap k _ b hb hb'
    · intro k
      obtain ⟨c,n,hn,hc,h⟩ := T.coeff u f g he k
      exact (extract_constant O k _ _ c n h hn).trans hc
  mult := C.mult
end FourierBlocks
end Hardy
