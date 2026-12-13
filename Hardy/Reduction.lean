import Hardy.QuotientSlices
noncomputable section
namespace Hardy
open Filter Topology Polynomial
variable {A : Partition} {H : Axes A} {M : H.Means}
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]

structure Restriction (M : H.Means) where
  q : ℕ → ℕ → H.R →ₗ[ℂ] ℂ
  short : ∀ k a, ShortForm (q k a)
  converge : ∀ (u : H.R) (f : H.E) (g : H.Y), u.val = rect f.val g.val →
    ∀ k, Tendsto (fun a => q k a u) atTop (𝓝 (M.d k u))
  D : ℕ → ℕ → ℕ
  left : ℕ → ℕ → H.E →ₗ[ℂ] ℂ[X]
  right : ℕ → ℕ → H.Y →ₗ[ℂ] ℂ[X]
  shortL : ∀ k a (u : H.E) (r : ℝ), 0 ≤ r → Small u.val r → ∀ z : ℂ, ‖z‖ ≤ 1 →
    ‖(left k a u).eval z‖ ≤ r
  shortR : ∀ k a (u : H.Y) (r : ℝ), 0 ≤ r → Small u.val r → ∀ z : ℂ, ‖z‖ ≤ 1 →
    ‖(right k a u).eval z‖ ≤ r
  pos : ∀ g : H.Y, g.val ∈ H.Z → ∀ᶠ k in atTop, ∀ a j, j ≤ D k a → (right k a g).coeff j = 0
  scalar : ∀ (u : H.R) (f : H.E) (g : H.Y), u.val = rect f.val g.val → ∀ k a,
    ((left k a f)*(right k a g)).coeff (D k a) = q k a u

namespace Restriction
variable (R : Restriction M) (D : H.Quot Q)
def pairings : Pairings (M.vertices D).levels where
  proj_sub := map_sub D.p
  repr := D.repr
  d := M.d
  q := R.q
  shortD := M.short
  shortQ := R.short
  descent u h := M.kill u ((D.ker u).mp h)
  levels n := ⟨(M.vertices D).mean n [], rfl,fun k h => M.mean_one D k n [] (by simp; omega)⟩
  atoms := pureSet H.E H.Y H.Y
  dense u := pure_dense (H.bdd H.analytic) H.bounded le_rfl u u.property
  convolution := by
    rintro u ⟨f,g,_,_,_,h⟩
    exact R.converge u f g h

def source : SourceTensor (M.vertices D).levels (R.pairings D) where
  E := H.E
  Y := H.Y
  closedE := M.closedE
  rows u x := box_rows H.E M.closedY u.property x
  pos := H.smallZ
  pos_small _ h := h.2
  positive := pureSet H.E H.Y H.Z
  sub := by
    rintro u ⟨f,g,hf,hg,_,h⟩
    exact ⟨f,g,hf,hg,g.property,h⟩
  denseZ u hu := pure_dense (H.bdd H.analytic) (H.bdd H.strictly) H.strictly u ((D.ker u).mp hu)
  decompose := by
    intro u hu
    by_cases h : u ∈ pureSet H.E H.Y H.Z
    · obtain ⟨f,g,hf,hg,hz,e⟩ := h
      exact ⟨f,g,hf,hg,fun x y => congrFun e (x,y), fun _ => ⟨hz,hg⟩⟩
    · obtain ⟨f,g,hf,hg,_,e⟩ := hu
      exact ⟨f,g,hf,hg,fun x y => congrFun e (x,y), fun t => (h t).elim⟩
  slices x ψ hb hz := ⟨⟨x,ψ,hb,hz⟩,(Axes.slice_exists M.closedY D ⟨x,ψ,hb,hz⟩).choose_spec⟩

def spectrum (a : ℕ → ℕ) : Spectrum (R.source D) a where
  D k := R.D k (a k)
  left := ⟨fun k => R.left k (a k),fun u => H.bdd H.analytic _ u.property,
    fun k => R.shortL k (a k)⟩
  right := ⟨fun k => R.right k (a k),fun u => H.bounded _ u.property,
    fun k => R.shortR k (a k)⟩
  positive g hg := (R.pos g hg.1).mono fun k h => h (a k)
  scalar u f g h k := R.scalar u f g (funext fun w => h w.1 w.2) k (a k)
end Restriction

def Obstruction : Prop :=
  ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y)
     (T : TaylorModel Y) (B : Localizer) (d : ℕ → ℕ)
     (O : B.Orbit T.R d) (F : Tests Y → Op Y),
     Cycle (boundaries O.W.x) F ∧ UnitDistance (boundaries O.W.x) F ∧
     NonzeroKernel (boundaries O.W.x) (ambientT Y) ∧ ¬ AP (Op Y) ∧ ¬ traceExact T.R

theorem from_restriction (R : Restriction M) : Obstruction ∧ ¬ AP Hinf ∧ ¬ UAP DiscAlgebra := by
  obtain ⟨B,g,v,c,⟨D⟩⟩ := H.quotient_exists
  obtain ⟨⟨Y,i,j,T,L,a,O,F,h⟩,hh⟩ := reduction_to_source (R.source D) (R.spectrum D)
  exact ⟨⟨Y,i,j,T,L,_,O,F,h⟩,hh⟩
end Hardy
