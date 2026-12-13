import Hardy.Approximation

noncomputable section
namespace Hardy

/- The introductory trace argument separated from the degree-one proof.
A = nuclear operators vanishing on K(X), N = nuclear operators on Y,
V = Y ⊗π Y*. Scalars have trivial actions. No surjectivity of the
cohomological comparison map is assumed or used. -/
variable {Y A N V : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup N] [NormedSpace ℂ N]
    [NormedAddCommGroup V] [NormedSpace ℂ V]

structure TraceData (Y A N V : Type) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup N] [NormedSpace ℂ N]
    [NormedAddCommGroup V] [NormedSpace ℂ V] where
  trace : V →L[ℂ] ℂ
  realization : V →L[ℂ] N
  pure : Y → (Y →L[ℂ] ℂ) → V
  separates : ∀ f g : V →L[ℂ] ℂ, (∀ y φ, f (pure y φ) = g (pure y φ)) → f = g
  down : A →L[ℂ] N
  up : N →L[ℂ] A
  pair : A →L[ℂ] A →L[ℂ] V
  balance : ∀ a b d, pair (a*b) d = pair a (b*d)
  product : ∀ a b, realization (pair a b) = down (a*b)
  left : Y → A
  right : (Y →L[ℂ] ℂ) → A
  factors : ∀ y φ, left y * right φ = up (realization (pure y φ))
  split : ∀ y φ, pair (left y) (right φ) = pure y φ

variable (D : TraceData Y A N V)

def TraceData.c (a b : A) := D.trace (D.pair a b)

theorem TraceData.cocycle (a b d : A) : D.c (a*b) d = D.c a (b*d) := by
  unfold TraceData.c; rw [D.balance]

theorem trace_criterion
    (grothendieck : AP Y ↔ ∃ tr : N →L[ℂ] ℂ, ∀ u, D.trace u = tr (D.realization u)) :
    AP Y ↔ ∃ h : A →L[ℂ] ℂ, ∀ a b, D.c a b = h (a*b) := by
  rw [grothendieck]
  constructor
  · rintro ⟨tr,htr⟩
    refine ⟨tr.comp D.down,fun a b => ?_⟩
    rw [TraceData.c,htr,D.product]; rfl
  · rintro ⟨h,hh⟩
    have e : D.trace = (h.comp D.up).comp D.realization := by
      apply D.separates
      intro y φ
      have hb := hh (D.left y) (D.right φ)
      rw [TraceData.c,D.split,D.factors] at hb
      exact hb
    exact ⟨h.comp D.up,fun u => DFunLike.congr_fun e u⟩

end Hardy
