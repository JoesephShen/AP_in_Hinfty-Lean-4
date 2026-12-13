import Hardy.Cylinders
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
noncomputable section
namespace Hardy
open Real
def cis (x : ℝ) := Complex.exp (x * Complex.I)
theorem cis_unit (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem chord_bound (x y : ℝ) : ‖cis x - cis y‖ ≤ |x-y| := by
  let a := (x+y)/2
  let b := (x-y)/2
  have add (u v : ℝ) : cis (u+v) = cis u * cis v := by
    simp [cis,add_mul,Complex.exp_add]
  have e : cis x - cis y = cis a * (cis b - cis (-b)) := by
    rw [mul_sub,← add,← add,show a+b=x by unfold a b; ring,
      show a + -b = y by unfold a b; ring]
  have h : cis b - cis (-b) = 2 * (Real.sin b : ℂ) * Complex.I := by
    simp only [cis,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin]
    ring
  rw [e,norm_mul,cis_unit,one_mul,h,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  norm_num
  have hb := Real.abs_sin_le_abs (x := b)
  unfold b at *
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
  linarith

theorem pi_bound : π ≤ 7/2 := by
  have hp := Real.pi_pos
  have h := Real.lt_tan (show 0 < π/6 by positivity) (show π/6 < π/2 by linarith)
  rw [Real.tan_pi_div_six] at h
  have h1 : (12:ℝ)/7 < √3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have h2 : (1:ℝ)/√3 < 7/12 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

theorem choose_cover {α : Type} (s : Finset α) (c : α → ℂ) (d : α) (r : ℝ) :
    ∃ a : ℂ → α, (∀ f : α → ℂ, Measurable (fun z => f (a z))) ∧
      ∀ z, (∃ i ∈ s, ‖z-c i‖ ≤ r) → ‖z-c (a z)‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => d,fun _ => measurable_const,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨a,h,e⟩ := ih
    refine ⟨fun z => if ‖z-c i‖ ≤ r then i else a z,fun f => ?_,?_⟩
    · simp only [apply_ite f]
      have hm : MeasurableSet {z : ℂ | ‖z-c i‖ ≤ r} :=
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
      exact Measurable.ite hm measurable_const (h f)
    · rintro z ⟨j,hj,hz⟩
      dsimp only
      split
      · assumption
      · rcases Finset.mem_insert.mp hj with rfl|hs
        · contradiction
        exact e z ⟨j,hs,hz⟩

theorem regular_arcs (q : ℕ) (hq : 0 < q) :
    ∃ (c : Fin q → ℂ) (a : ℂ → Fin q), (∀ j, ‖c j‖ = 1) ∧
    (∀ z : ℂ, ‖z‖ = 1 → ‖z-c (a z)‖ ≤ 7/(2*(q:ℝ))) ∧
    ∀ f : Fin q → ℂ, Measurable (fun z => f (a z)) := by
  let d : ℝ := 2*π/q
  have hp := Real.pi_pos
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hd : 0 < d := by unfold d; positivity
  have eq : d*q = 2*π := div_mul_cancel₀ _ hq'.ne'
  let c := fun j : Fin q => cis (π - (j.val + (1:ℝ)/2)*d)
  obtain ⟨a,hm,ha⟩ := choose_cover Finset.univ c ⟨0,hq⟩ (7/(2*(q:ℝ)))
  refine ⟨c,a,fun _ => cis_unit _,fun z hz => ha z ?_,hm⟩
  let x := Complex.arg z
  have hx : -π < x := Complex.neg_pi_lt_arg z
  have hy : x ≤ π := Complex.arg_le_pi z
  have he : cis x = z := by simpa [cis,x,hz] using Complex.norm_mul_exp_arg_mul_I z
  let u := (π-x)/d
  have hu : 0 ≤ u := div_nonneg (by linarith) hd.le
  have hl : u < q := (div_lt_iff₀ hd).mpr (by linarith)
  let i : Fin q := ⟨⌊u⌋₊,(Nat.floor_lt hu).mpr hl⟩
  have low : (i.val:ℝ)*d ≤ π-x := (le_div_iff₀ hd).mp (Nat.floor_le hu)
  have high : π-x < ((i.val:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one u)
  refine ⟨i,Finset.mem_univ _,?_⟩
  rw [← he]
  unfold c
  apply (chord_bound _ _).trans
  apply le_trans (b := d/2)
  · rw [abs_le]
    constructor <;> linarith
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [pi_bound]
end Hardy
