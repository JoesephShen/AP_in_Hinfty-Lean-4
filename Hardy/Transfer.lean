import Hardy.Spaces
import Hardy.Obstruction


noncomputable section
namespace Hardy


variable {ι Q R Ω σ X K : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- Abstract consequences needed of the split representation. The space K
is intended to be the compact operators and the commutator factors through K. -/
structure Split (X K : Type) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup K] [NormedSpace ℂ K] where
  s : Hinf →L[ℂ] Op X
  p : Op X →L[ℂ] Hinf
  section_id : ∀ f, p (s f) = f
  x : X
  l : X →L[ℂ] ℂ
  unit_x : ‖x‖ = 1
  unit_l : ‖l‖ = 1
  pair : l x = 1
  apK : AP K
  comm : ∀ T : Op X, ∃ (k : Op X →L[ℂ] K) (j : K →L[ℂ] Op X),
    ∀ U, j (k U) = T*U-U*T

variable (S : Split X K) (C : Coeff ι (Op X))

def UnitDistance (F : ι → Op X) :=
  (∀ G ∈ C.M, ∀ r : ℝ, 0 ≤ r → (∀ i, ‖F i-G i‖ ≤ r) → 1 ≤ r) ∧
  ∀ ε : ℝ, 0 < ε → ∃ G ∈ C.M, ∀ i, ‖F i-G i‖ ≤ 1+ε

theorem obstruction (f : ι → Hinf) (hk : RelCompact f)
    (hc : Cycle C f) (hd : UnitDistance C (fun i => S.s (f i))) :
    Outer C (fun i => S.s (f i)) ∧ ¬ AP Hinf ∧ ¬ AP (Op X) ∧ ¬ UAP DiscAlgebra := by
  let F := fun i => S.s (f i)
  have hc' : Cycle C F := hc.map S.s
  have hk' : RelCompact F := by
    obtain ⟨A,hA,h⟩ := hk
    exact ⟨_,hA.image S.s.continuous,fun i => ⟨_,h i,rfl⟩⟩
  have out : Outer C F := by
    constructor
    · intro T
      obtain ⟨k,j,hj⟩ := S.comm T
      exact deriv_mem C F hc' hk' T S.apK k j hj
    · rintro ⟨G,hg,he⟩
      obtain ⟨H,hh,h0⟩ := distance_test C F hc' S.x S.l S.unit_x S.unit_l S.pair G hg 0
        le_rfl (by intro T i; rw [he T,sub_self,norm_zero,zero_mul])
      exact (by norm_num : ¬ (1:ℝ) ≤ 0) (hd.1 H hh 0 le_rfl h0)
  have noAP : ¬ AP Hinf := by
    intro ha
    exact out.2 ⟨F,exact_of_AP C f S.s ha hk hc,fun _ => rfl⟩
  exact ⟨out,noAP,fun ha => noAP (ha.retract S.s S.p S.section_id),disc_corollary noAP⟩

end Hardy
