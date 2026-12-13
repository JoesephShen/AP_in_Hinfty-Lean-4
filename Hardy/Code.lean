import Hardy.Walk
import Mathlib.Algebra.Polynomial.Roots


noncomputable section
namespace Hardy
open Polynomial
open scoped ComplexConjugate

abbrev Alphabet (q : ℕ) := Option (Fin (4*q) × Fin (4*q))
abbrev Pairs (q : ℕ) := Alphabet q × Alphabet q

/-- A degree-four code for the pair of child labels, including absence. -/
theorem code_exists (k : Type) [Field k] [Fintype k] (q : ℕ)
    (hq : 1024 ≤ q) (hk : Fintype.card k = q) :
    ∃ P : Pairs q → k[X], Function.Injective P ∧ ∀ x, (P x).natDegree ≤ 4 := by
  classical
  have ha : Fintype.card (Pairs q) ≤ Fintype.card (Fin 5 → k) := by
    simpa [Pairs, Alphabet, Fintype.card_fun, hk, pow_two] using label_capacity q hq
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ha
  let P (x : Pairs q) : k[X] := ∑ i : Fin 5, monomial i.val (e x i)
  have hc (x : Pairs q) (i : Fin 5) : (P x).coeff i.val = e x i := by
    unfold P
    rw [finsetSum_coeff, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Finsupp.single_apply, Fin.val_ne_of_ne hji, Ne.symm (Fin.val_ne_of_ne hji)]
    · simp
  refine ⟨P, ?_, ?_⟩
  · intro x y he
    apply e.injective
    funext i
    rw [← hc, ← hc, he]
  · intro x
    have bound (s : Finset (Fin 5)) :
        (∑ i ∈ s, monomial i.val (e x i)).natDegree ≤ 4 := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact natDegree_add_le _ _ |>.trans (max_le
          ((natDegree_monomial_le _).trans (by omega)) ih)
    exact bound Finset.univ

/-- Uniform in the choice of finite field of the prescribed order. -/
theorem tower_code (l : ℕ) (k : Type) [Field k] [Fintype k]
    (hk : Fintype.card k = 1024 * 4^l) :
    ∃ P : Pairs (1024 * 4^l) → k[X],
      Function.Injective P ∧ ∀ x, (P x).natDegree ≤ 4 := by
  apply code_exists k _ _ hk
  have h : 0 < (4:ℕ)^l := by positivity
  omega

variable {k C : Type} [Field k]

theorem collision_indices (P : C → k[X]) (hi : Function.Injective P)
    (hd : ∀ x, (P x).natDegree ≤ 4) (x y : C) :
    ∃ A : List k, A.length ≤ 4 ∧
      ∀ i, i ∈ A ↔ x ≠ y ∧ (P x).eval i = (P y).eval i := by
  classical
  by_cases e : x = y
  · exact ⟨[], by simp, by simp [e]⟩
  let p := P x - P y
  have hp : p ≠ 0 := sub_ne_zero.mpr (hi.ne e)
  refine ⟨p.roots.toList, ?_, ?_⟩
  · rw [Multiset.length_toList]
    exact (card_roots' p).trans ((natDegree_sub_le _ _).trans (max_le (hd x) (hd y)))
  · intro i
    rw [Multiset.mem_toList, mem_roots hp]
    simp [p,eval_sub,sub_eq_zero,e]

theorem phase_error {u v ξ : ℂ} {t : ℝ} (_ht : 0 < t)
    (_hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hξ : ‖ξ‖ = 1)
    (h1 : ‖u-ξ‖ ≤ 7*t/2) (h2 : ‖v-ξ‖ ≤ 7*t/2) :
    ‖1 - (conj ξ)^2 * u * v‖ ≤ 7*t := by
  have he : conj ξ * ξ = 1 := by rw [Complex.conj_mul',hξ]; norm_num
  have h3 : 1 - (conj ξ)^2*u*v =
      (conj ξ)^2*((ξ-u)*v + ξ*(ξ-v)) := by
    calc
      _ = (conj ξ * ξ)^2 - (conj ξ)^2*u*v := by rw [he,one_pow]
      _ = _ := by ring
  rw [h3,norm_mul,norm_pow,RCLike.norm_conj,hξ,one_pow,one_mul]
  apply le_trans (norm_add_le _ _)
  rw [norm_mul,norm_mul,hξ,norm_sub_rev ξ u,norm_sub_rev ξ v]
  nlinarith [mul_le_of_le_one_right (norm_nonneg (u-ξ)) hv]

/-- From a polynomial code and a circle partition to the node used by the scan. -/
theorem make_node (P : C → k[X]) (hi : Function.Injective P)
    (hd : ∀ x, (P x).natDegree ≤ 4) (x y : C) (i j : k)
    (u v : ℂ) (center : k → ℂ) (hc : ∀ a, ‖center a‖ = 1)
    (t : ℝ) (ht : 0 < t) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (h1 : ‖u-center i‖ ≤ 7*t/2) (h2 : ‖v-center j‖ ≤ 7*t/2)
    [DecidableEq C] [DecidableEq k] :
    Nonempty (Node t (decide (x=y)) (decide ((i,(P x).eval i) = (j,(P y).eval j)))) := by
  obtain ⟨A,hn,hA⟩ := collision_indices P hi hd x y
  let z := fun a => (conj (center a))^2 * u * v
  refine ⟨⟨A.map z,by simpa using hn, ?_, ?_⟩⟩
  · intro w hw
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hw
    simp only [z,norm_mul,norm_pow,RCLike.norm_conj,hc,one_pow,one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans hu
  · intro hdif heq
    have hg := Prod.mk.inj (of_decide_eq_true heq)
    obtain ⟨rfl,hg⟩ := hg
    exact ⟨z i,List.mem_map.mpr ⟨i,(hA i).mpr ⟨of_decide_eq_false hdif,hg⟩,rfl⟩,
      phase_error ht hu hv (hc i) h1 h2⟩
end Hardy

