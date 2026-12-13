import Hardy.Haar
noncomputable section
namespace Hardy
open Polynomial
axiom poly_max (p : ℂ[X]) (s : ℝ) :
  (∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ s) → ∀ z : ℂ, ‖z‖ ≤ 1 → ‖p.eval z‖ ≤ s

namespace ProductFejer
variable {A : Partition} {C : Coordinates A stamp} {k : ℕ} (T : ProductFejer C k)
def shift (a : ℕ) : ℕ := (4*a+1)^T.dim

theorem upper (a : ℕ) (i : Freq) (hi : i ∈ T.grid a) :
    indexAt a i ≤ (T.shift a : ℤ) := by
  have h := digits_bound (4*a+1) (by omega) i (fun j hj => by
    have := T.digit a i hi j hj
    omega)
  rw [T.size a i hi] at h
  unfold shift indexAt
  push_cast
  exact (le_abs_self _).trans h.le

theorem sign (a : ℕ) (i : Freq) (hi : i ∈ T.grid a) :
    (0 < indexAt a i ↔ 0 < leading i) ∧ (indexAt a i = 0 ↔ leading i = 0) :=
  fejer_sign a i fun j hj => by
    have := T.digit a i hi j hj
    omega

theorem nonneg (a : ℕ) (i : Freq) (hi : i ∈ T.grid a) (f : C.E)
    (h : T.c a i (emb C f) ≠ 0) : 0 ≤ indexAt a i := by
  rcases (T.low _ (f.property.2 k) a i hi h).eq_or_lt with he|hl
  · exact ((T.sign a i hi).2.mpr he.symm).ge
  exact ((T.sign a i hi).1.mpr hl).le

def left (a : ℕ) : C.E →ₗ[ℂ] ℂ[X] :=
  ∑ i ∈ T.grid a, (monomial (indexAt a i).toNat).comp ((T.c a i).comp (emb C))
def right (a : ℕ) : C.Y →ₗ[ℂ] ℂ[X] :=
  ∑ i ∈ T.grid a, (monomial ((T.shift a : ℤ)-indexAt a i).toNat).comp (T.r a i)

theorem left_bound (a : ℕ) (f : C.E) (s : ℝ) (hs : 0 ≤ s) (h : Small f.val s) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → ‖(T.left a f).eval z‖ ≤ s := by
  apply poly_max
  intro z hz
  refine le_trans (le_of_eq (congrArg norm ?_)) (T.sup₁ a (4*a+1) (emb C f) s hs h z hz)
  rw [left,LinearMap.sum_apply,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [LinearMap.comp_apply,eval_monomial]
  by_cases hc : T.c a i (emb C f) = 0
  · simp [hc]
  rw [← zpow_natCast,Int.toNat_of_nonneg (T.nonneg a i hi f hc)]
  rfl

theorem right_bound (a : ℕ) (g : C.Y) (s : ℝ) (hs : 0 ≤ s) (h : Small g.val s) :
    ∀ z : ℂ, ‖z‖ ≤ 1 → ‖(T.right a g).eval z‖ ≤ s := by
  apply poly_max
  intro z hz
  have he : (T.right a g).eval z =
      z ^ T.shift a * ∑ i ∈ T.grid a, T.r a i g * z ^ (-indexAt a i) := by
    rw [right,LinearMap.sum_apply,eval_finsetSum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [LinearMap.comp_apply,eval_monomial]
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; simp)
    rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (T.upper a i hi)),
      sub_eq_add_neg,zpow_add₀ hn,zpow_natCast]
    ring
  rw [he,norm_mul,norm_pow,hz,one_pow,one_mul]
  exact T.sup₂ a (4*a+1) g s hs h z hz

theorem gap (g : C.Y) (hg : g.val ∈ C.cone k true) (a j : ℕ) (hj : j ≤ T.shift a) :
    (T.right a g).coeff j = 0 := by
  rw [right,LinearMap.sum_apply,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  simp only [LinearMap.comp_apply,coeff_monomial,Finsupp.single_apply]
  by_cases hr : T.r a i g = 0
  · simp [hr]
  have := T.high _ hg a i hi hr
  obtain ⟨p,q⟩ := T.sign a i hi
  split <;> first | rfl | omega

theorem coefficient (u : C.axes.R) (f : C.E) (g : C.Y) (h : u.val = rect f.val g.val) (a : ℕ) :
    ((T.left a f)*(T.right a g)).coeff (T.shift a) = T.avg a (4*a+1) (incl C u) := by
  rw [T.orth (incl C u) (emb C f) g h,left,right,LinearMap.sum_apply,LinearMap.sum_apply,
    Finset.sum_mul,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [LinearMap.comp_apply,monomial_mul_monomial,coeff_monomial,Finsupp.single_apply]
  by_cases hc : T.c a i (emb C f) = 0
  · simp [hc]
  have hn := T.nonneg a i hi f hc
  have hb := T.upper a j hj
  unfold indexAt at *
  split <;> split <;> first | rfl | omega
end ProductFejer
end Hardy
