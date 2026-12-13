import Hardy.Approximation
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.ContinuousMap.Bounded.Normed

noncomputable section
namespace Hardy

def disc := Metric.ball (0 : ℂ) 1
def closedDisc := Metric.closedBall (0 : ℂ) 1

open scoped BoundedContinuousFunction
open Classical in
def extend (s : Set ℂ) (f : s →ᵇ ℂ) (z : ℂ) : ℂ := if h : z ∈ s then f ⟨z,h⟩ else 0

def analyticPart (s : Set ℂ) : Submodule ℂ (s →ᵇ ℂ) where
  carrier := {f | DifferentiableOn ℂ (extend s f) disc}
  zero_mem' := by
    have e : extend s 0 = fun _ => 0 := by ext; simp [extend]
    change DifferentiableOn ℂ (extend s 0) disc
    rw [e]; exact differentiableOn_const _
  add_mem' := by
    intro f g hf hg
    change DifferentiableOn ℂ (extend s f) disc at hf
    change DifferentiableOn ℂ (extend s g) disc at hg
    have e : extend s (f+g) = fun z => extend s f z + extend s g z := by
      funext z; by_cases h : z ∈ s <;> simp [extend,h]
    change DifferentiableOn ℂ (extend s (f+g)) disc
    rw [e]; exact hf.add hg
  smul_mem' := by
    intro c f hf
    change DifferentiableOn ℂ (extend s f) disc at hf
    have e : extend s (c • f) = fun z => c • extend s f z := by
      funext z; by_cases h : z ∈ s <;> simp [extend,h]
    change DifferentiableOn ℂ (extend s (c • f)) disc
    rw [e]; exact hf.const_smul c

abbrev Hinf := ↥(analyticPart disc)
abbrev DiscAlgebra := ↥(analyticPart closedDisc)
abbrev Bidual (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  (E →L[ℂ] ℂ) →L[ℂ] ℂ

/-- Lindenstrauss, remark after Question 8, used only in this direction. -/
axiom discUAP_bid : UAP DiscAlgebra → UAP (Bidual DiscAlgebra)

/-- González–Kania, Example 4.4.2, with no isometry assumed. -/
axiom discSplit : ∃ (j : Hinf →L[ℂ] Bidual DiscAlgebra)
    (p : Bidual DiscAlgebra →L[ℂ] Hinf), ∀ x, p (j x) = x

theorem disc_corollary (h : ¬ AP Hinf) : ¬ UAP DiscAlgebra := by
  intro ha
  obtain ⟨j,p,hj⟩ := discSplit
  exact h (((discUAP_bid ha).retract j p hj).ap)

end Hardy
