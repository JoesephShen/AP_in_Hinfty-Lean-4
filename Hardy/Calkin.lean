import Hardy.Transfer
import Mathlib.Analysis.Normed.Operator.Bilinear

noncomputable section
namespace Hardy

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Pointwise form of commutativity of the quotient. No linear lifting
of commutators is part of the input. -/
theorem comm_factors (p : Op X →L[ℂ] Hinf)
    (comm : ∀ T U, p (T*U) = p (U*T)) (T : Op X) :
    ∃ (k : Op X →L[ℂ] ↥p.ker) (j : ↥p.ker →L[ℂ] Op X),
      ∀ U, j (k U) = T*U-U*T := by
  let m := ContinuousLinearMap.compL ℂ X X X
  let d : Op X →L[ℂ] Op X := m T - m.flip T
  have hd : ∀ U, d U ∈ p.ker := by
    intro U
    change p (T*U-U*T) = 0
    rw [map_sub, comm T U, sub_self]
  exact ⟨d.codRestrict p.ker hd, p.ker.subtypeL, fun _ => rfl⟩

/-- External data from the split Taylor representation. We use the
pointwise product so that no second Hardy space model is needed. -/
structure Representation (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  s : Hinf →L[ℂ] Op X
  p : Op X →L[ℂ] Hinf
  left : ∀ f, p (s f) = f
  product : ∀ T U z, (p (T*U)).val z = (p T).val z * (p U).val z
  shortS : ∀ f, ‖s f‖ ≤ ‖f‖
  shortP : ∀ T, ‖p T‖ ≤ ‖T‖

namespace Representation
variable (R : Representation X)

theorem comm (T U : Op X) : R.p (T*U) = R.p (U*T) := by
  apply Subtype.ext
  ext z
  rw [R.product, R.product, mul_comm]

theorem isometry (f : Hinf) : ‖R.s f‖ = ‖f‖ := by
  apply le_antisymm (R.shortS f)
  simpa only [R.left] using R.shortP (R.s f)

theorem remainder (T : Op X) : T - R.s (R.p T) ∈ R.p.ker := by
  change R.p (T - R.s (R.p T)) = 0
  rw [map_sub, R.left, sub_self]

theorem best_lift (f : Hinf) (T : Op X) (h : R.p T = f) :
    ‖R.s f‖ ≤ ‖T‖ := by
  rw [R.isometry, ← h]
  exact R.shortP T

def split (h : AP ↥R.p.ker) (x : X) (l : X →L[ℂ] ℂ)
    (hx : ‖x‖ = 1) (hl : ‖l‖ = 1) (he : l x = 1) : Split X ↥R.p.ker where
  s := R.s
  p := R.p
  section_id := R.left
  x := x
  l := l
  unit_x := hx
  unit_l := hl
  pair := he
  apK := h
  comm := comm_factors R.p R.comm

end Representation
end Hardy
