import Hardy.Order
noncomputable section
namespace Hardy

abbrev Freq := List ℤ
def indexAt (a : ℕ) (v : Freq) := encode (4*a+1) v

theorem separate (a : ℕ) (v w : Freq) (e : v.length = w.length)
    (h : ∀ i ∈ v, |i| ≤ (a:ℤ)) (g : ∀ i ∈ w, |i| ≤ (a:ℤ))
    (eq : indexAt a v = indexAt a w) : v = w := by
  induction v generalizing w with
  | nil => simpa using e.symm
  | cons i v ih =>
    cases w with
    | nil => simp at e
    | cons j w =>
      simp only [List.length_cons,Nat.succ.injEq] at e
      simp only [List.forall_mem_cons] at h g
      let b : ℤ := 4*a+1
      have hn : 0 < b := by unfold b; omega
      have hd (u : Freq) (hu : ∀ i ∈ u, |i| ≤ (a:ℤ)) :
          2*|encode b u| < b^u.length := by
        induction u with
        | nil => simp [encode]
        | cons i u ih' =>
          simp only [List.forall_mem_cons] at hu
          have h1 : 2*|i| ≤ b-1 := by unfold b; omega
          have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos hn u.length).le
          rw [encode,List.length_cons,pow_succ]
          have h3 := abs_add_le (i*b^u.length) (encode b u)
          rw [abs_mul,abs_of_pos (pow_pos hn u.length)] at h3
          nlinarith [ih' hu.2]
      have hv := hd v h.2
      have hw := hd w g.2
      change encode b (i::v) = encode b (j::w) at eq
      rw [encode,encode,e] at eq
      rw [e] at hv
      have hi : i = j := by
        have hp := pow_pos hn w.length
        have p := le_abs_self (encode b v)
        have q := le_abs_self (encode b w)
        have r := neg_le_abs (encode b v)
        have s := neg_le_abs (encode b w)
        rcases lt_trichotomy i j with l|l|l
        · have := mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) hp.le
          rw [add_mul,one_mul] at this
          linarith only [this,hv,hw,p,q,r,s,eq]
        · exact l
        · have := mul_le_mul_of_nonneg_right (show j+1 ≤ i by omega) hp.le
          rw [add_mul,one_mul] at this
          linarith only [this,hv,hw,p,q,r,s,eq]
      subst j
      exact congrArg (List.cons i) (ih w e h.2 g.2 (add_left_cancel eq))
end Hardy
